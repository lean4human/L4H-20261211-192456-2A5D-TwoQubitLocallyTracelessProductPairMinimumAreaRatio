import RangeBridge
import Normalize

open MeasureTheory Set
open scoped Pointwise ENNReal Kronecker

namespace TwoA5D

private def unitInterval : Set ℝ := Icc (-1) 1

/-- The square of all two-qubit expectation pairs at the attaining observables. -/
def unitSquare : Set (ℝ × ℝ) := unitInterval ×ˢ unitInterval

/-- The separable diamond at the attaining observables. -/
def unitDiamond : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => ((p.1+p.2)/2, (p.1-p.2)/2)) '' unitSquare

private theorem ellipse_segment (θ ε : ℝ) (hc : Real.cos θ = ε) (hs : Real.sin θ = 0) :
    ellipse θ = (fun t : ℝ => (t, ε*t)) '' unitInterval := by
  rw [ellipse_eq_image_planeDisk]
  ext p
  constructor
  · rintro ⟨⟨z,x⟩, hz, rfl⟩
    change z^2 + x^2 ≤ 1 at hz
    refine ⟨z, ⟨by nlinarith only [hz, sq_nonneg x], by nlinarith only [hz, sq_nonneg x]⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change ε*z = Real.cos θ*z + Real.sin θ*x
      simp [hc,hs]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z,0), ?_, ?_⟩
    · change z^2 + (0 : ℝ)^2 ≤ 1
      have h := mul_nonneg (show 0 ≤ 1-z by linarith [hz.2])
        (show 0 ≤ 1+z by linarith [hz.1])
      nlinarith only [h]
    · apply Prod.ext
      · rfl
      · change Real.cos θ*z + Real.sin θ*0 = ε*z
        simp [hc,hs]

private theorem ellipse_zero : ellipse 0 = (fun t : ℝ => (t,t)) '' unitInterval := by
  simpa using ellipse_segment 0 1 Real.cos_zero Real.sin_zero

private theorem ellipse_pi : ellipse Real.pi = (fun t : ℝ => (t,-t)) '' unitInterval := by
  simpa using ellipse_segment Real.pi (-1) Real.cos_pi Real.sin_pi

private theorem affine_mean_pair_x (x y : ℝ) :
    ((1+x)/2) • ((1,y) : ℝ × ℝ) + ((1-x)/2) • (-1,y) = (x,y) := by
  apply Prod.ext
  · change ((1+x)/2)*1 + ((1-x)/2)*(-1) = x
    ring
  · change ((1+x)/2)*y + ((1-x)/2)*y = y
    ring

private theorem affine_mean_pair_y (x y : ℝ) :
    ((1+y)/2) • ((x,1) : ℝ × ℝ) + ((1-y)/2) • (x,-1) = (x,y) := by
  apply Prod.ext
  · change ((1+y)/2)*x + ((1-y)/2)*x = x
    ring
  · change ((1+y)/2)*1 + ((1-y)/2)*(-1) = y
    ring

theorem convexHull_ellipse_zero_pi : convexHull ℝ (ellipse 0 ∪ ellipse Real.pi) = unitSquare := by
  let hull := convexHull ℝ (ellipse 0 ∪ ellipse Real.pi)
  have hconv : Convex ℝ hull := convex_convexHull _ _
  have h₁ : (1,1) ∈ hull :=
    subset_convexHull ℝ _ (Or.inl (ellipse_zero ▸ ⟨1, by norm_num [unitInterval], rfl⟩))
  have h₂ : (1,-1) ∈ hull :=
    subset_convexHull ℝ _ (Or.inr (ellipse_pi ▸ ⟨1, by norm_num [unitInterval], rfl⟩))
  have h₃ : (-1,1) ∈ hull :=
    subset_convexHull ℝ _ (Or.inr (ellipse_pi ▸ ⟨-1, by norm_num [unitInterval], by norm_num⟩))
  have h₄ : (-1,-1) ∈ hull :=
    subset_convexHull ℝ _ (Or.inl (ellipse_zero ▸ ⟨-1, by norm_num [unitInterval], rfl⟩))
  apply Set.Subset.antisymm
  · apply convexHull_min _ ((convex_Icc _ _).prod (convex_Icc _ _))
    rw [ellipse_zero, ellipse_pi]
    rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ⟨hx,hx⟩
    · exact ⟨hx, by exact ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hmid {p q : ℝ × ℝ} (hp : p ∈ hull) (hq : q ∈ hull) {z : ℝ}
        (hz : z ∈ unitInterval) :
        ((1+z)/2) • p + ((1-z)/2) • q ∈ hull :=
      hconv hp hq (by linarith [hz.1]) (by linarith [hz.2]) (by ring)
    have hright : (1,y) ∈ hull := affine_mean_pair_y 1 y ▸ hmid h₁ h₂ hy
    have hleft : (-1,y) ∈ hull := affine_mean_pair_y (-1) y ▸ hmid h₃ h₄ hy
    exact affine_mean_pair_x x y ▸ hmid hright hleft hx

theorem mean_ellipse_pi_zero : (1/2 : ℝ) • (ellipse Real.pi + ellipse 0) = unitDiamond := by
  rw [ellipse_pi, ellipse_zero]
  ext p
  constructor
  · intro hp
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hp
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_add.mp hw
    refine ⟨(x,y),⟨hx,hy⟩, ?_⟩
    apply Prod.ext
    · change (x+y)/2 = (1/2)* (y+x)
      ring
    · change (x-y)/2 = (1/2)*(-y+x)
      ring
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    refine Set.mem_smul_set.mpr ⟨_, Set.mem_add.mpr ⟨_, ⟨y,hy,rfl⟩, _, ⟨x,hx,rfl⟩, rfl⟩, ?_⟩
    apply Prod.ext
    · change (1/2)*(y+x) = (x+y)/2
      ring
    · change (1/2)*(-y+x) = (x-y)/2
      ring

theorem volume_unitSquare : volume unitSquare = 4 := by
  change ((volume : Measure ℝ).prod volume) (unitInterval ×ˢ unitInterval) = 4
  rw [Measure.prod_prod, unitInterval, Real.volume_Icc]
  norm_num

theorem volume_unitDiamond : volume unitDiamond = 2 := by
  have h := TwoQubitSectorArea.volume_linearImage (1/2) (1/2) (1/2) (-1/2) unitSquare
  have heq : (fun p : ℝ × ℝ => (1/2*p.1+1/2*p.2, 1/2*p.1+(-1/2)*p.2)) =
      (fun p : ℝ × ℝ => ((p.1+p.2)/2,(p.1-p.2)/2)) := by
    funext p
    apply Prod.ext <;> ring
  rw [heq, volume_unitSquare] at h
  unfold unitDiamond
  rw [h]
  norm_num
  calc
    _ = ENNReal.ofReal (1/2) * ENNReal.ofReal 4 := by norm_num
    _ = ENNReal.ofReal ((1/2) * 4) := (ENNReal.ofReal_mul (by norm_num)).symm
    _ = 2 := by norm_num

theorem fullJointRange_attaining :
    Heca.TwoQubit.jointRange Heca.TwoQubit.density
      (pauliProductPair (Real.pi/2) (Real.pi/2)) = pairToFinTwo '' unitSquare := by
  change TwoQubitRange.jointRange _ = _
  rw [fullJointRange_pauliProductPair, sub_self, show Real.pi/2+Real.pi/2 = Real.pi by ring,
    convexHull_ellipse_zero_pi]

theorem sepJointRange_attaining :
    Heca.TwoQubit.jointRange Heca.TwoQubit.separable
      (pauliProductPair (Real.pi/2) (Real.pi/2)) = pairToFinTwo '' unitDiamond := by
  change {x : Fin 2 → ℝ | ∃ ρ, IsSeparable ρ ∧
      x = (fun i => (ρ * pauliProductPair (Real.pi/2) (Real.pi/2) i).trace.re)} = _
  rw [sepJointRange_pauliProductPair_exact, sub_self,
    show Real.pi/2+Real.pi/2 = Real.pi by ring, mean_ellipse_pi_zero]

private theorem pauliPlane_hermitian (θ : ℝ) : (pauliPlane θ).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlane, -Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem pauliPlane_trace (θ : ℝ) : (pauliPlane θ).trace = 0 := by
  simp [pauliPlane, Matrix.trace_fin_two_of]

theorem attaining_pair_isLocallyTracelessProduct (i : Fin 2) :
    Heca.TwoQubit.isLocallyTracelessProduct (pauliProductPair (Real.pi/2) (Real.pi/2) i) := by
  have h (θ : ℝ) : Heca.TwoQubit.isLocallyTracelessProduct (pauliPlane θ ⊗ₖ pauliPlane θ) :=
    ⟨pauliPlane θ, pauliPlane θ, pauliPlane_hermitian θ, pauliPlane_hermitian θ,
      pauliPlane_trace θ, pauliPlane_trace θ, rfl⟩
  fin_cases i
  · exact h 0
  · exact h (Real.pi/2)

/-- The two Pauli tensors give the attaining member of the frozen range of ratios. -/
theorem half_mem_frozen_ratios :
    (1/2 : ℝ≥0∞) ∈ {r : ℝ≥0∞ | ∃ A : Fin 2 → Bipartite,
      (∀ i, Heca.TwoQubit.isLocallyTracelessProduct (A i)) ∧
      0 < volume (Heca.TwoQubit.jointRange Heca.TwoQubit.density A) ∧
      r = volume (Heca.TwoQubit.jointRange Heca.TwoQubit.separable A) /
        volume (Heca.TwoQubit.jointRange Heca.TwoQubit.density A)} := by
  refine ⟨pauliProductPair (Real.pi/2) (Real.pi/2), attaining_pair_isLocallyTracelessProduct, ?_, ?_⟩
  · rw [fullJointRange_attaining, volume_pairToFinTwo_image, volume_unitSquare]
    norm_num
  · rw [sepJointRange_attaining, fullJointRange_attaining, volume_pairToFinTwo_image,
      volume_pairToFinTwo_image, volume_unitDiamond, volume_unitSquare]
    calc
      (1/2 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ)/2) := by simp
      _ = ENNReal.ofReal ((2 : ℝ)/4) := by norm_num
      _ = 2/4 := by
        simpa using ENNReal.ofReal_div_of_pos (x := 2) (y := 4) (by norm_num)

end TwoA5D
