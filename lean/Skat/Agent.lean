import Skat.Knowledge

/-!
# Players

An `Agent` answers the questions the game engine asks. Agents keep private
state in `IO.Ref`s captured by their closures, so humans, bots and remote
players all fit the same record (the Haskell version needed existential
wrappers and two separate classes for bidding and playing).
-/

namespace Skat

/-- What a seat knows during the auction. -/
structure AuctionView where
  seat : Seat
  hand : CardSet
  /-- Highest value each seat has bid or held so far (0 if it never did). -/
  history : Vector Nat 3
  /-- Seats that have passed. -/
  passed : Vector Bool 3 := #v[false, false, false]
deriving Inhabited

structure Agent where
  name : String
  /-- A new deal starts; the seat and its ten cards. -/
  newDeal : Seat → CardSet → IO Unit := fun _ _ => pure ()
  /--
  As the bidding player: the smallest value that may be bid is given. Answer
  with a bid of at least that value (jump bids are allowed, ISkO 3.3.2) or
  `none` to pass.
  -/
  bid : AuctionView → Nat → IO (Option Nat)
  /-- As the listening player: hold `value`? -/
  hold : AuctionView → Nat → IO Bool
  /-- Won the auction at the given bid: play without picking up the skat? -/
  playHand : AuctionView → Nat → IO Bool
  /-- After picking up the skat: given the twelve cards, the two to put away. -/
  discard : AuctionView → CardSet → Nat → IO CardSet
  /-- Announce the contract; the flag tells whether the skat stayed untouched. -/
  declare : AuctionView → Nat → Bool → IO Contract
  /-- Choose a card to play. -/
  play : PlayView → IO Card
  /-- The game is over. -/
  finish : GameResult → IO Unit := fun _ => pure ()

end Skat