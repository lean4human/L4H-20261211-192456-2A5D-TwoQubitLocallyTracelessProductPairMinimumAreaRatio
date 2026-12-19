import HullGeometry
import SectorArea

open MeasureTheory Set
open scoped ENNReal

namespace TwoQubitArea

open TwoQubitSectorArea (lowerSector upperSector standardTriangle)

def firstQuadrant : Set Point := {p | 0 < p.1 ∧ 0 < p.2}

private theorem ellipse_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : Point} (hp : p ∈ ellipse a b) :
    (p.1/a)^2+(p.2/b)^2≤1 := by
  rcases hp with ⟨⟨x,y⟩,h,rfl⟩
  change (a*x/a)^2+(b*y/b)^2≤1
  rwa [mul_comm a x, mul_div_cancel_right₀ _ ha.ne', mul_comm b y,
    mul_div_cancel_right₀ _ hb.ne']

theorem quadrant_hull_contained {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ Real.pi / 2) :
    hull (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y) ∩ firstQuadrant ⊆
      (lowerSector x ∪ upperSector y) ∪
        ((fun p : Point => (Real.cos x ^ 2 * p.1 + Real.cos y ^ 2 * p.2,
          Real.sin x ^ 2 * p.1 + Real.sin y ^ 2 * p.2)) '' standardTriangle) := by
  let a := Real.cos x
  let b := Real.sin x
  let c := Real.cos y
  let d := Real.sin y
  have hy₀ : 0 < y := hx.trans_lt hxy
  have hx₂ : x < Real.pi/2 := hxy.trans_le hy
  have ha : 0 < a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hx₂⟩
  have hb : 0 ≤ b := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hc : 0 ≤ c := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hy
  have hd : 0 < d := Real.sin_pos_of_pos_of_lt_pi hy₀ (by linarith [Real.pi_pos])
  have hca : c < a := Real.strictAntiOn_cos
    ⟨hx,by linarith [Real.pi_pos]⟩ ⟨hy₀.le,by linarith [Real.pi_pos]⟩ hxy
  have hbd : b < d := Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos],hx₂.le⟩ ⟨by linarith [Real.pi_pos],hy⟩ hxy
  have hK : a^2+b^2=1 := Real.cos_sq_add_sin_sq x
  have hL : c^2+d^2=1 := Real.cos_sq_add_sin_sq y
  intro p hp
  obtain ⟨hH, hq⟩ := hp
  obtain ⟨hpx, hpy⟩ := hq
  have hsum := hull_first_quadrant_sum_le hK hL hH
  by_cases hlo : a^2*p.2 ≤ b^2*p.1
  · have hb' : 0 < b := by
      by_contra! h
      have e : b = 0 := le_antisymm h hb
      rw [e, zero_pow (by norm_num), zero_mul] at hlo
      exact (not_lt_of_ge hlo) (by positivity)
    obtain hmem := hull_lower_sector ha hb' hc hca.le hK hL hH hpy.le hlo
    exact Or.inl (Or.inl (TwoQubitSectorArea.mem_lowerSector hx ha hb' hpx.le hpy.le
      (ellipse_div_sq ha hb' hmem) hlo))
  by_cases hhi : d^2*p.1 ≤ c^2*p.2
  · have hc' : 0 < c := by
      by_contra! h
      have e : c = 0 := le_antisymm h hc
      rw [e, zero_pow (by norm_num), zero_mul] at hhi
      exact (not_lt_of_ge hhi) (by positivity)
    obtain hmem := hull_upper_sector hc' hd hb hbd.le hK hL hH hpx.le hhi
    exact Or.inl (Or.inr (TwoQubitSectorArea.mem_upperSector hy hc' hd hpx.le hpy.le
      (ellipse_div_sq hc' hd hmem) hhi))
  have hsq : c^2 < a^2 := by nlinarith
  exact Or.inr (TwoQubitSectorArea.mem_tangent_triangle hK hL hsq
    (le_of_lt (lt_of_not_ge hhi)) (le_of_lt (lt_of_not_ge hlo)) hsum)

theorem quadrant_hull_area_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ Real.pi / 2) :
    volume (hull (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y) ∩ firstQuadrant) ≤
      ENNReal.ofReal ((Real.cos x ^ 2 - Real.cos y ^ 2 +
      Real.cos x * Real.sin x * x + Real.cos y * Real.sin y * (Real.pi/2-y))/2) := by
  refine (measure_mono (quadrant_hull_contained hx hxy hy)).trans ?_
  let triangle : Set Point := (fun p : Point =>
    (Real.cos x ^ 2 * p.1 + Real.cos y ^ 2 * p.2,
      Real.sin x ^ 2 * p.1 + Real.sin y ^ 2 * p.2)) '' standardTriangle
  refine ((measure_union_le (μ := (volume : Measure Point))
    (lowerSector x ∪ upperSector y) triangle).trans
    (add_le_add_left (measure_union_le (μ := (volume : Measure Point))
      (lowerSector x) (upperSector y)) (volume triangle))).trans_eq ?_
  dsimp [triangle]
  rw [TwoQubitSectorArea.volume_lowerSector hx (hxy.le.trans hy),
    TwoQubitSectorArea.volume_upperSector (hx.trans hxy.le) hy,
    TwoQubitSectorArea.volume_tangent_triangle (Real.cos_sq_add_sin_sq x)
      (Real.cos_sq_add_sin_sq y)]
  · have hc (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ Real.pi/2) : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) ht'
    have hs (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ Real.pi/2) : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos])
    have hcx := hc x hx (hxy.le.trans hy)
    have hcy := hc y (hx.trans hxy.le) hy
    have hsx := hs x hx (hxy.le.trans hy)
    have hsy := hs y (hx.trans hxy.le) hy
    have hca : Real.cos y ≤ Real.cos x := (Real.strictAntiOn_cos
      ⟨hx,by linarith [Real.pi_pos]⟩ ⟨hx.trans hxy.le,by linarith [Real.pi_pos]⟩ hxy).le
    have hdiff : 0 ≤ Real.cos x ^ 2 - Real.cos y ^ 2 := by nlinarith
    rw [← ENNReal.ofReal_add (by positivity) (by positivity [sub_nonneg.mpr hy]),
      ← ENNReal.ofReal_add (by positivity [sub_nonneg.mpr hy]) (by positivity)]
    congr 1
    ring
  · have hcx : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (hxy.le.trans hy)
    have hcy : 0 ≤ Real.cos y :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hy
    have hca := (Real.strictAntiOn_cos
      ⟨hx,by linarith [Real.pi_pos]⟩ ⟨hx.trans hxy.le,by linarith [Real.pi_pos]⟩ hxy).le
    nlinarith

end TwoQubitArea
