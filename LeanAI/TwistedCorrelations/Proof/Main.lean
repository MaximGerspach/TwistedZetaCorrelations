/-
  The main theorem of "Twisted Correlations of Zeta Zeros", as stated in the frozen
  file `Statement.lean`.
-/
import LeanAI.TwistedCorrelations.Proof.Distinct

namespace TwistedCorrelations.Proof

/-- **Theorem 1.2** of the paper, together with the convergence of its series and integrals. -/
theorem mainTheorem : MainTheorem :=
  ⟨convergence, partI, partII, partIII⟩

end TwistedCorrelations.Proof
