import Mathlib

namespace TwoA5DEllipseScalar

/-- The scalar estimate comparing the hull sector formula with the lower
bound on the Minkowski sum from mixed-area monotonicity. -/
theorem hull_sector_bound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ Real.pi / 2) :
    Real.cos x ^ 2 - Real.cos y ^ 2 +
        Real.cos x * Real.sin x * (x - Real.pi / 4) +
        Real.cos y * Real.sin y * (Real.pi / 4 - y) ≤ Real.cos x * Real.sin y := by
  have hp := Real.pi_pos
  have hp₄ := Real.pi_lt_four
  have hx' : x ≤ Real.pi / 2 := hxy.trans hy
  have hy' : 0 ≤ y := hx.trans hxy
  have hcx : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hx'
  have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hcy : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hy
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy' (by linarith)
  have hslack₁ : Real.cos x * (1 - Real.cos x) ≤
      Real.cos x * Real.sin y - (Real.cos x ^ 2 - Real.cos y ^ 2) := by
    have h : 0 ≤ (1 - Real.sin y) * (1 + Real.sin y - Real.cos x) :=
      mul_nonneg (sub_nonneg.mpr (Real.sin_le_one y))
        (by linarith [Real.cos_le_one x])
    nlinarith only [h, Real.sin_sq_add_cos_sq y]
  have hslack₂ : Real.sin y * (1 - Real.sin y) ≤
      Real.cos x * Real.sin y - (Real.cos x ^ 2 - Real.cos y ^ 2) := by
    have h : 0 ≤ (1 - Real.cos x) * (1 + Real.cos x - Real.sin y) :=
      mul_nonneg (sub_nonneg.mpr (Real.cos_le_one x))
        (by linarith [Real.sin_le_one y])
    nlinarith only [h, Real.sin_sq_add_cos_sq y]
  by_cases h₁ : x ≤ Real.pi / 4
  · have hterm₁ : Real.cos x * Real.sin x * (x - Real.pi / 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hcx hsx) (sub_nonpos.mpr h₁)
    have hangle₂ : Real.pi / 4 - y ≤ 1 - Real.sin y := by
      linarith [Real.sin_le hy']
    have hterm₂ : Real.cos y * Real.sin y * (Real.pi / 4 - y) ≤
        Real.sin y * (1 - Real.sin y) := by
      calc
        _ ≤ Real.cos y * Real.sin y * (1 - Real.sin y) :=
          mul_le_mul_of_nonneg_left hangle₂ (mul_nonneg hcy hsy)
        _ = Real.cos y * (Real.sin y * (1 - Real.sin y)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hsy (sub_nonneg.mpr (Real.sin_le_one y)))
          (Real.cos_le_one y)
    linarith
  · have hterm₂ : Real.cos y * Real.sin y * (Real.pi / 4 - y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hcy hsy) (by linarith)
    have hangle₁ : x - Real.pi / 4 ≤ 1 - Real.cos x := by
      have h := Real.sin_le (sub_nonneg.mpr hx')
      rw [Real.sin_pi_div_two_sub] at h
      linarith
    have hterm₁ : Real.cos x * Real.sin x * (x - Real.pi / 4) ≤
        Real.cos x * (1 - Real.cos x) := by
      calc
        _ ≤ Real.cos x * Real.sin x * (1 - Real.cos x) :=
          mul_le_mul_of_nonneg_left hangle₁ (mul_nonneg hcx hsx)
        _ = Real.sin x * (Real.cos x * (1 - Real.cos x)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hcx (sub_nonneg.mpr (Real.cos_le_one x)))
          (Real.sin_le_one x)
    linarith

/-- The endpoint-safe scalar bound in the support-curvature proof. -/
theorem support_curvature_scalar_bound {φ : ℝ} (hφ : 0 ≤ φ) (hφ' : φ ≤ Real.pi) :
    φ ≤ 4 * Real.tan (φ / 4) := by
  have h := Real.le_tan (x := φ / 4) (by linarith) (by linarith [Real.pi_pos])
  linarith

end TwoA5DEllipseScalar
