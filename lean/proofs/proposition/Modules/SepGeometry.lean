import Mathlib

open Set
open scoped Pointwise

namespace TwoA5D

noncomputable def circlePoint (t : ℝ) : ℝ × ℝ := (Real.cos t, Real.sin t)

def planeDisk : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 ≤ 1}

noncomputable def planeExpectation (a : ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.cos a * x.1 + Real.sin a * x.2

noncomputable def productCoordinates (α β : ℝ) (x y : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * y.1, planeExpectation α x * planeExpectation β y)

noncomputable def ellipseBoundary (a : ℝ) : Set (ℝ × ℝ) :=
  Set.range fun t : ℝ => (Real.cos t, Real.cos (t - a))

noncomputable def ellipse (a : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (ellipseBoundary a)

noncomputable def angularProductRange (α β : ℝ) : Set (ℝ × ℝ) :=
  Set.range fun ts : ℝ × ℝ => productCoordinates α β (circlePoint ts.1) (circlePoint ts.2)

noncomputable def diskProductRange (α β : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ x ∈ planeDisk, ∃ y ∈ planeDisk, productCoordinates α β x y = z}

theorem circlePoint_mem_disk (t : ℝ) : circlePoint t ∈ planeDisk := by
  change Real.cos t ^ 2 + Real.sin t ^ 2 ≤ 1
  linarith only [Real.sin_sq_add_cos_sq t]

theorem exists_radial_of_mem_planeDisk {x : ℝ × ℝ} (hx : x ∈ planeDisk) :
    ∃ r ∈ Icc (0 : ℝ) 1, ∃ t, x = r • circlePoint t := by
  let z : ℂ := ⟨x.1, x.2⟩
  have hnorm : ‖z‖ ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x.1 * x.1 + x.2 * x.2 = _
    ring
  refine ⟨‖z‖, ⟨norm_nonneg _, ?_⟩, Complex.arg z, Prod.ext ?_ ?_⟩
  · change x.1 ^ 2 + x.2 ^ 2 ≤ 1 at hx
    nlinarith only [hnorm, hx, norm_nonneg z]
  · exact (Complex.norm_mul_cos_arg z).symm
  · exact (Complex.norm_mul_sin_arg z).symm

theorem convex_planeDisk : Convex ℝ planeDisk := by
  intro x hx y hy a b ha hb hab
  change x.1 ^ 2 + x.2 ^ 2 ≤ 1 at hx
  change y.1 ^ 2 + y.2 ^ 2 ≤ 1 at hy
  change (a*x.1+b*y.1)^2 + (a*x.2+b*y.2)^2 ≤ 1
  have hsq (s t : ℝ) : (a*s+b*t)^2 ≤ a*s^2+b*t^2 := by
    have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (s-t))
    rw [show b = 1-a by linarith] at h ⊢
    nlinarith only [h]
  have h₁ := mul_le_mul_of_nonneg_left hx ha
  have h₂ := mul_le_mul_of_nonneg_left hy hb
  nlinarith only [hsq x.1 y.1, hsq x.2 y.2, h₁, h₂, hab]

theorem convexHull_circlePoint : convexHull ℝ (Set.range circlePoint) = planeDisk := by
  apply Set.Subset.antisymm
  · exact convexHull_min (Set.range_subset_iff.mpr circlePoint_mem_disk) convex_planeDisk
  · intro x hx
    obtain ⟨r, hr, t, rfl⟩ := exists_radial_of_mem_planeDisk hx
    have h₁ : circlePoint t ∈ convexHull ℝ (Set.range circlePoint) :=
      subset_convexHull ℝ _ ⟨t,rfl⟩
    have h₂ : circlePoint (t+Real.pi) ∈ convexHull ℝ (Set.range circlePoint) :=
      subset_convexHull ℝ _ ⟨t+Real.pi,rfl⟩
    have h := (convex_convexHull ℝ _) h₁ h₂
      (a := (1+r)/2) (b := (1-r)/2) (by linarith [hr.1]) (by linarith [hr.2]) (by ring)
    convert h using 1
    apply Prod.ext
    · change r * Real.cos t = (1+r)/2 * Real.cos t + (1-r)/2 * Real.cos (t+Real.pi)
      rw [Real.cos_add_pi]
      ring
    · change r * Real.sin t = (1+r)/2 * Real.sin t + (1-r)/2 * Real.sin (t+Real.pi)
      rw [Real.sin_add_pi]
      ring

/-- This linear image remains valid for the two degenerate projected ellipses. -/
noncomputable def ellipseLinear (a : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, planeExpectation a p)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change Real.cos a * (x.1 + y.1) + Real.sin a * (x.2 + y.2) = _
      simp [planeExpectation]
      ring
  map_smul' r x := by
    apply Prod.ext
    · rfl
    · change Real.cos a * (r*x.1) + Real.sin a * (r*x.2) = _
      simp [planeExpectation]
      ring

theorem ellipse_eq_image_planeDisk (a : ℝ) : ellipse a = ellipseLinear a '' planeDisk := by
  rw [ellipse, ← convexHull_circlePoint, LinearMap.image_convexHull]
  congr 1
  rw [← Set.range_comp]
  apply congrArg Set.range
  funext t
  apply Prod.ext
  · rfl
  · change Real.cos (t-a) = Real.cos a * Real.cos t + Real.sin a * Real.sin t
    rw [Real.cos_sub]
    ring

private theorem angular_identity (α β t u : ℝ) :
    productCoordinates α β (circlePoint t) (circlePoint u) =
      (1/2 : ℝ) •
        ((Real.cos (t+u), Real.cos ((t+u)-(α+β))) +
          (Real.cos (t-u), Real.cos ((t-u)-(α-β))) : ℝ × ℝ) := by
  apply Prod.ext
  · change Real.cos t * Real.cos u = (1/2 : ℝ) * (Real.cos (t+u) + Real.cos (t-u))
    rw [Real.cos_add, Real.cos_sub]
    ring
  · change (Real.cos α * Real.cos t + Real.sin α * Real.sin t) *
      (Real.cos β * Real.cos u + Real.sin β * Real.sin u) =
      (1/2 : ℝ) * (Real.cos ((t+u)-(α+β)) + Real.cos ((t-u)-(α-β)))
    rw [show (t+u)-(α+β) = (t-α)+(u-β) by ring,
      show (t-u)-(α-β) = (t-α)-(u-β) by ring, Real.cos_add (t-α) (u-β),
      Real.cos_sub (t-α) (u-β),
      Real.cos_sub t α, Real.cos_sub u β]
    ring

theorem angularProductRange_eq (α β : ℝ) :
    angularProductRange α β = (1/2 : ℝ) • (ellipseBoundary (α+β) + ellipseBoundary (α-β)) := by
  apply Set.Subset.antisymm
  · rintro z ⟨⟨t,u⟩, rfl⟩
    exact Set.mem_smul_set.mpr ⟨_, Set.mem_add.mpr ⟨_, ⟨t+u, rfl⟩, _, ⟨t-u, rfl⟩, rfl⟩,
      (angular_identity α β t u).symm⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hz
    obtain ⟨_, ⟨s, rfl⟩, _, ⟨d, rfl⟩, rfl⟩ := Set.mem_add.mp hw
    refine ⟨((s+d)/2, (s-d)/2), ?_⟩
    change productCoordinates α β (circlePoint ((s+d)/2)) (circlePoint ((s-d)/2)) = _
    rw [angular_identity, show (s+d)/2 + (s-d)/2 = s by ring,
      show (s+d)/2 - (s-d)/2 = d by ring]

theorem convexHull_angularProductRange (α β : ℝ) :
    convexHull ℝ (angularProductRange α β) =
      (1/2 : ℝ) • (ellipse (α+β) + ellipse (α-β)) := by
  rw [angularProductRange_eq, convexHull_smul, convexHull_add]
  rfl

private theorem zero_mem_angular_convexHull (α β : ℝ) :
    (0 : ℝ × ℝ) ∈ convexHull ℝ (angularProductRange α β) := by
  let z := productCoordinates α β (circlePoint 0) (circlePoint 0)
  have hz : z ∈ convexHull ℝ (angularProductRange α β) :=
    subset_convexHull ℝ _ ⟨(0,0), rfl⟩
  have hneg : -z ∈ convexHull ℝ (angularProductRange α β) := by
    apply subset_convexHull ℝ _
    refine ⟨(0 + Real.pi, 0), ?_⟩
    apply Prod.ext <;> simp [z, circlePoint, productCoordinates, planeExpectation]
  have hm := (convex_convexHull ℝ _ ) hz hneg (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  convert hm using 1
  module

theorem convexHull_diskProductRange (α β : ℝ) :
    convexHull ℝ (diskProductRange α β) =
      (1/2 : ℝ) • (ellipse (α+β) + ellipse (α-β)) := by
  rw [← convexHull_angularProductRange]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro z ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r, hr, t, rfl⟩ := exists_radial_of_mem_planeDisk hx
    obtain ⟨s, hs, u, rfl⟩ := exists_radial_of_mem_planeDisk hy
    have hrs₀ : 0 ≤ r*s := mul_nonneg hr.1 hs.1
    have hrs₁ : r*s ≤ 1 := (mul_le_of_le_one_left hs.1 hr.2).trans hs.2
    have hm : productCoordinates α β (circlePoint t) (circlePoint u) ∈
        convexHull ℝ (angularProductRange α β) :=
      subset_convexHull ℝ _ ⟨(t,u), rfl⟩
    have h := (convex_convexHull ℝ _) hm (zero_mem_angular_convexHull α β)
      (a := r*s) (b := 1-r*s) hrs₀ (sub_nonneg.mpr hrs₁) (by ring)
    rw [smul_zero, add_zero] at h
    convert h using 1
    apply Prod.ext <;> simp [productCoordinates, planeExpectation] <;> ring
  · apply convexHull_mono
    rintro _ ⟨⟨t,u⟩, rfl⟩
    exact ⟨circlePoint t, circlePoint_mem_disk t, circlePoint u, circlePoint_mem_disk u, rfl⟩

end TwoA5D
