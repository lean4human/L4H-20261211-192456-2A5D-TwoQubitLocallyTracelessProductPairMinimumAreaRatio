import SepGeometry
import HullGeometry

open Set
open scoped Pointwise

namespace TwoA5D

/-- Diagonal coordinates on the plane of the two expectation values. -/
noncomputable def axisEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
  invFun p := (p.1 - p.2, p.1 + p.2)
  left_inv p := by apply Prod.ext <;> dsimp <;> ring
  right_inv p := by apply Prod.ext <;> dsimp <;> ring
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' r p := by
    apply Prod.ext <;> change _ = r * _ <;> dsimp <;> ring

@[simp] theorem axisEquiv_apply (p : ℝ × ℝ) :
    axisEquiv p = ((p.1 + p.2) / 2, (p.2 - p.1) / 2) := rfl

noncomputable def axisAngle (t : ℝ) : ℝ := Real.arccos (Real.cos t) / 2

theorem axisAngle_mem_Icc (t : ℝ) : axisAngle t ∈ Icc 0 (Real.pi / 2) := by
  exact ⟨div_nonneg (Real.arccos_nonneg _) (by norm_num),
    div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num)⟩

theorem axisAngle_order {α β : ℝ} (hα : α ∈ Icc 0 Real.pi) (hβ : β ∈ Icc 0 Real.pi) :
    axisAngle (α - β) ≤ axisAngle (α + β) := by
  have hcos : Real.cos (α + β) ≤ Real.cos (α - β) := by
    rw [Real.cos_add, Real.cos_sub]
    linarith only [mul_nonneg (Real.sin_nonneg_of_mem_Icc hα) (Real.sin_nonneg_of_mem_Icc hβ)]
  exact div_le_div_of_nonneg_right (Real.antitone_arccos hcos) (by norm_num)

private def diagMap (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1, b * p.2)
  map_add' p q := by apply Prod.ext <;> dsimp <;> ring
  map_smul' r p := by
    apply Prod.ext <;> change _ = r * _ <;> dsimp <;> ring

private theorem axis_boundary_point (t v : ℝ) :
    axisEquiv (Real.cos v, Real.cos (v - t)) =
      diagMap (Real.cos (t/2)) (Real.sin (t/2)) (circlePoint (v-t/2)) := by
  let w := v - t / 2
  have h₁ : v = w + t / 2 := by dsimp [w]; ring
  have h₂ : v - t = w - t / 2 := by dsimp [w]; ring
  have hcos₁ := congrArg Real.cos h₁
  have hcos₂ := congrArg Real.cos h₂
  apply Prod.ext
  · change (Real.cos v + Real.cos (v-t)) / 2 = Real.cos (t/2) * Real.cos w
    rw [hcos₁, hcos₂, Real.cos_add w (t/2), Real.cos_sub w (t/2)]
    ring
  · change (Real.cos (v-t) - Real.cos v) / 2 = Real.sin (t/2) * Real.sin w
    rw [hcos₁, hcos₂, Real.cos_add w (t/2), Real.cos_sub w (t/2)]
    ring

private theorem axis_image_boundary (t : ℝ) :
    axisEquiv '' ellipseBoundary t =
      diagMap (Real.cos (t/2)) (Real.sin (t/2)) '' Set.range circlePoint := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨circlePoint (v-t/2), ⟨v-t/2, rfl⟩, (axis_boundary_point t v).symm⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨(Real.cos (v+t/2), Real.cos ((v+t/2)-t)), ⟨v+t/2, rfl⟩, ?_⟩
    rw [axis_boundary_point, show v + t/2 - t/2 = v by ring]

private theorem ellipse_neg_left (a b : ℝ) :
    TwoQubitArea.ellipse (-a) b = TwoQubitArea.ellipse a b := by
  ext p
  constructor <;> rintro ⟨⟨x,y⟩, h, rfl⟩ <;>
    exact ⟨(-x,y), by simpa [TwoQubitArea.disk] using h, by simp⟩

private theorem ellipse_neg_right (a b : ℝ) :
    TwoQubitArea.ellipse a (-b) = TwoQubitArea.ellipse a b := by
  ext p
  constructor <;> rintro ⟨⟨x,y⟩, h, rfl⟩ <;>
    exact ⟨(x,-y), by simpa [TwoQubitArea.disk] using h, by simp⟩

private theorem ellipse_abs (a b : ℝ) :
    TwoQubitArea.ellipse |a| |b| = TwoQubitArea.ellipse a b := by
  rcases abs_choice a with ha | ha <;> rcases abs_choice b with hb | hb <;>
    simp only [ha, hb, ellipse_neg_left, ellipse_neg_right]

private theorem half_angle_abs (t : ℝ) :
    |Real.cos (t/2)| = Real.cos (axisAngle t) ∧
      |Real.sin (t/2)| = Real.sin (axisAngle t) := by
  have hu := axisAngle_mem_Icc t
  have hcu : 0 ≤ Real.cos (axisAngle t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu.1], hu.2⟩
  have hsu : 0 ≤ Real.sin (axisAngle t) :=
    Real.sin_nonneg_of_mem_Icc ⟨hu.1, by linarith [Real.pi_pos, hu.2]⟩
  have h₁ : Real.cos (2 * (t/2)) = Real.cos t := by ring_nf
  have h₂ : Real.cos (2 * axisAngle t) = Real.cos t := by
    rw [show 2 * axisAngle t = Real.arccos (Real.cos t) by unfold axisAngle; ring,
      Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
  rw [Real.cos_two_mul] at h₁ h₂
  have hc : Real.cos (t/2)^2 = Real.cos (axisAngle t)^2 := by linarith only [h₁,h₂]
  have hs : Real.sin (t/2)^2 = Real.sin (axisAngle t)^2 := by
    linarith only [hc, Real.sin_sq_add_cos_sq (t/2), Real.sin_sq_add_cos_sq (axisAngle t)]
  exact ⟨((sq_eq_sq_iff_abs_eq_abs _ _).mp hc).trans (abs_of_nonneg hcu),
    ((sq_eq_sq_iff_abs_eq_abs _ _).mp hs).trans (abs_of_nonneg hsu)⟩

/-- The rotated angle ellipse has nonnegative semiaxes, including at degenerate endpoints. -/
theorem image_axis_ellipse (t : ℝ) :
    axisEquiv '' ellipse t =
      TwoQubitArea.ellipse (Real.cos (axisAngle t)) (Real.sin (axisAngle t)) := by
  have hsigned : axisEquiv '' ellipse t =
      TwoQubitArea.ellipse (Real.cos (t/2)) (Real.sin (t/2)) := by
    change axisEquiv.toLinearMap '' convexHull ℝ (ellipseBoundary t) = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (axisEquiv '' ellipseBoundary t) = _
    rw [axis_image_boundary, ← LinearMap.image_convexHull, convexHull_circlePoint]
    rfl
  obtain ⟨hcos, hsin⟩ := half_angle_abs t
  rw [hsigned, ← ellipse_abs (Real.cos (t/2)) (Real.sin (t/2)), hcos, hsin]

theorem image_axis_hull (t₁ t₂ : ℝ) :
    axisEquiv '' convexHull ℝ (ellipse t₁ ∪ ellipse t₂) =
      TwoQubitArea.hull (Real.cos (axisAngle t₁)) (Real.sin (axisAngle t₁))
        (Real.cos (axisAngle t₂)) (Real.sin (axisAngle t₂)) := by
  change axisEquiv.toLinearMap '' convexHull ℝ (ellipse t₁ ∪ ellipse t₂) = _
  rw [LinearMap.image_convexHull, Set.image_union]
  change convexHull ℝ ((axisEquiv '' ellipse t₁) ∪ (axisEquiv '' ellipse t₂)) = _
  rw [image_axis_ellipse, image_axis_ellipse]
  rfl

theorem image_axis_mean (t₁ t₂ : ℝ) :
    axisEquiv '' ((1/2 : ℝ) • (ellipse t₁ + ellipse t₂)) =
      (1/2 : ℝ) • (TwoQubitArea.ellipse (Real.cos (axisAngle t₁)) (Real.sin (axisAngle t₁)) +
        TwoQubitArea.ellipse (Real.cos (axisAngle t₂)) (Real.sin (axisAngle t₂))) := by
  rw [Set.image_smul_comm _ _ _ (axisEquiv.map_smul (1/2 : ℝ))]
  have h :
      axisEquiv '' (ellipse t₁ + ellipse t₂) = (axisEquiv '' ellipse t₁) + (axisEquiv '' ellipse t₂) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, hs, rfl⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hs
      exact Set.mem_add.mpr ⟨axisEquiv x, ⟨x,hx,rfl⟩, axisEquiv y, ⟨y,hy,rfl⟩,
        (axisEquiv.map_add x y).symm⟩
    · intro z hz
      obtain ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, rfl⟩ := Set.mem_add.mp hz
      exact ⟨x+y, Set.mem_add.mpr ⟨x,hx,y,hy,rfl⟩, axisEquiv.map_add x y⟩
  rw [h, image_axis_ellipse, image_axis_ellipse]

end TwoA5D
