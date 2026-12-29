# Attribution

The `Gomoku/` checker library and `Bench/Embed.lean` in this directory are adapted from
Peixu Yan's `gomoku-15x15-proof-v2.2` (Zenodo DOI `10.5281/zenodo.25215790`, MIT license
for code/checkers; CC BY 4.0 for certificate data).

Changes made in this fork (`lean_p0/`):
- Specialized `Counts`, `Certificate.turn`, `Certificate.RootOK`, `Packed.sameTurn`, and
  `rootTest` to the one-extra-White-stone root invariant (`nb + 1 = nw` for Black to move,
  `nb = nw` for White to move) required for color-swapped `WhiteWin 15 p₀` proofs.
- Added `classRootP0`, `MatchesClassP0`, `classP0Test`, `checkClassP0`, and
  `verifiedClassP0_bound` with bound `≤ 225`.
