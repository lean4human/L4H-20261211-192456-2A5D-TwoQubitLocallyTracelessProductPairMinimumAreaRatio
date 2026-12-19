import FrozenReduction
import NormalizedRatio

open Matrix

namespace TwoA5D

theorem canonicalPair_eq_pauliProductPair (α β : ℝ) :
    Heca.TwoQubit.canonicalPair α β = pauliProductPair α β := by
  have hAxis (a : ℝ) : Heca.TwoQubit.planarAxis a = pauliPlane a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Heca.TwoQubit.planarAxis, Heca.TwoQubit.qubit, pauliPlane]
    rw [← Complex.ofReal_sin, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  have hZ : Heca.TwoQubit.pauliZ = pauliPlane 0 := by
    rw [← hAxis]
    simp [Heca.TwoQubit.planarAxis, Heca.TwoQubit.pauliZ]
  funext i
  fin_cases i <;> simp [Heca.TwoQubit.canonicalPair, pauliProductPair,hAxis,hZ]

end TwoA5D
