# Rule-based engines

A **rule-based engine** decides every move by a fixed function of what its seat can see: no
search or simulation at decision time and no learned weights beyond a few hand-set constants. It
is written as ordered lists of rules `condition → action` in a small language (files `*.skr`,
"Skat rules"), parsed and interpreted by the Lean referee itself.

This page is being written together with the implementation.
