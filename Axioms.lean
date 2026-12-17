/-
  Checks the two main results.  Run, after `lake build`:

      lake env lean Axioms.lean

  The two `example`s check that the proofs have exactly the types stated in
  `Statement.lean` and `Corollaries.lean`.  Both `#print axioms` lines should report
  `[propext, Classical.choice, Quot.sound]`, the standard axioms of Lean and Mathlib.
-/
import TwistedCorrelations

example : TwistedCorrelations.MainTheorem := TwistedCorrelations.Proof.mainTheorem
example : TwistedCorrelations.Corollaries := TwistedCorrelations.Proof.corollaries

#print axioms TwistedCorrelations.Proof.mainTheorem
#print axioms TwistedCorrelations.Proof.corollaries
