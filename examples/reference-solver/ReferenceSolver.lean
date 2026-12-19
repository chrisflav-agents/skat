import Skat

/-! The reference open-hand solver (`Skat.Solver`) as a leaderboard submission. -/

def main : IO Unit :=
  Skat.Sdk.serve
    { name := "reference-solver", author := "Christian Merten", capabilities := #["solve"]
      games := #["suit", "grand", "null"], solve := some Skat.Sdk.referenceSolve }
