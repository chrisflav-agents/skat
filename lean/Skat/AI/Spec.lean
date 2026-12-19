import Skat.AI.Engine
import Skat.AI.Simple

/-!
# Agent specifications

Agents for matches and evaluations are named by a spec string: `simple`,
`random`, or `engine` optionally followed by settings, e.g.
`engine:worlds=16,samples=12,threshold=-20,inference=0`.

Engine settings: `worlds` (PIMC worlds per card), `oversample`, `inference`
(0/1), `samples` (sampled deals per bidding evaluation), `kinds` (game kinds
considered), `discards` (discards tried per kind), `threshold` (minimum
expected score to bid on), `tasks` (parallel tasks per decision), `model` (weights
file of a learned location model), `alpha` (its temperature in percent), `joint`
(weights file of a joint model of the hidden cards to draw the worlds from) and
`value` (weights file of a learned hand evaluation for bidding), `auction` (weights
file of a learned card location model for the auction weighting the deals of
the sampled bidding and skat evaluation), `bidalpha` and `bidoversample`.
-/

namespace Skat.AI

private def setting (cfg : EngineConfig) (kv : String) : Except String EngineConfig := do
  let (key, value) ← match kv.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad setting '{kv}', expected key=value"
  let nat : Except String Nat := match value.toNat? with
    | some n => pure n
    | none => throw s!"setting {key} expects a number"
  let int : Except String Int := match value.toInt? with
    | some n => pure n
    | none => throw s!"setting {key} expects an integer"
  match key with
  | "worlds" => return { cfg with pimc.worlds := ← nat }
  | "oversample" => return { cfg with pimc.oversample := ← nat }
  | "inference" => return { cfg with pimc.inference := (← nat) != 0 }
  | "samples" => return { cfg with bid.samples := ← nat }
  | "kinds" => return { cfg with bid.kinds := ← nat }
  | "discards" => return { cfg with bid.discards := ← nat }
  | "threshold" => return { cfg with bid.threshold := Float.ofInt (← int) }
  | "auction" => return { cfg with bid.auctionPath := value }
  | "bidalpha" => return { cfg with bid.alpha := (← nat).toFloat / 100.0 }
  | "bidoversample" => return { cfg with bid.oversample := ← nat }
  | "value" => return { cfg with bid.valuePath := value }
  | "model" => return { cfg with pimc.modelPath := value }
  | "alpha" => return { cfg with pimc.alpha := (← nat).toFloat / 100.0 }
  | "joint" => return { cfg with pimc.jointPath := value }
  | "tasks" => return { cfg with pimc.tasks := ← nat, bid.tasks := ← nat }
  | _ => throw s!"unknown engine setting {key}"

/-- Parse the settings of an engine spec (the part after `engine:`). -/
def parseEngineConfig (settings : String) (base : EngineConfig := {}) :
    Except String EngineConfig :=
  ((settings.splitOn ",").filter (· ≠ "")).foldlM setting base

/-- An agent factory for a spec; `tasks` is the parallelism each engine may use. -/
def agentOfSpec (spec : String) (tasks : Nat) (verbose : Bool := false) :
    Except String (Nat → IO Agent) := do
  match spec.splitOn ":" with
  | ["simple"] => return fun seed => simpleAgent spec .firstLegal seed
  | ["random"] => return fun seed => simpleAgent spec .random seed
  | "engine" :: rest =>
    let base : EngineConfig :=
      { pimc := { tasks }, bid := { tasks }, verbose }
    let cfg ← parseEngineConfig (":".intercalate rest) base
    return fun seed => do
      engineAgent spec { cfg with pimc := ← cfg.pimc.load, bid := ← cfg.bid.load } seed
  | _ => throw s!"unknown agent '{spec}' (use simple, random or engine[:settings])"

end Skat.AI