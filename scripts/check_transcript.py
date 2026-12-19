"""Validate transcripts of skat-league against the protocol's JSON Schema.

Usage:
  check_transcript.py TRANSCRIPT...

A transcript (written by `skat-league conformance --transcript FILE` or
`skat-league run --transcripts DIR`) has one line per message:
{"dir": "to" | "from", "request": TYPE, "message": {...}}. Messages to the
program are checked against `request_TYPE` or `notification_TYPE`, answers
against `answer_TYPE` (or `answer_error`). Messages of types the protocol
does not define (the conformance suite sends some on purpose) are skipped.
Needs the `jsonschema` package.
"""
import json
import pathlib
import sys

import jsonschema

SCHEMA = pathlib.Path(__file__).resolve().parent.parent / "docs" / "protocol.schema.json"


def main(paths):
    schema = json.loads(SCHEMA.read_text())
    defs = schema["$defs"]

    def validator(name):
        return jsonschema.Draft202012Validator({"$ref": f"#/$defs/{name}", "$defs": defs})

    validators = {name: validator(name) for name in defs}
    errors = 0
    checked = 0
    for path in paths:
        for n, line in enumerate(pathlib.Path(path).read_text().splitlines(), 1):
            entry = json.loads(line)
            msg = entry["message"]
            if entry["dir"] == "to":
                kind = msg.get("type", "")
                names = [f"request_{kind}" if "id" in msg else f"notification_{kind}"]
            else:
                names = [f"answer_{entry['request']}", "answer_error"]
            names = [name for name in names if name in validators]
            if not names:
                continue
            checked += 1
            problems = [list(validators[name].iter_errors(msg)) for name in names]
            if all(problems):
                errors += 1
                best = min(problems, key=len)
                print(f"{path}:{n}: {names[0]}: {best[0].message}\n  {json.dumps(msg)[:300]}")
    print(f"{checked} messages checked, {errors} invalid")
    return 1 if errors else 0


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1:]))
