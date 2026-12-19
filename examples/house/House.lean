import Skat

/-! The house agent of the leaderboard (`Skat.AI.houseAgent`) as a submission. -/

def main : IO Unit :=
  Skat.Sdk.serve
    { name := "house", author := "Christian Merten", capabilities := #["bidding", "play"]
      games := #["suit", "grand", "null"]
      agent := some fun seat => Skat.AI.houseAgent seat.val }
