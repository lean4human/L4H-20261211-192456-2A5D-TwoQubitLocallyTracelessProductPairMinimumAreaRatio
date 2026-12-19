import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace TwoQubitSectorArea

abbrev Point := ℝ × ℝ

/-- The closed unit disk sector of angles from zero to t. -/
noncomputable def sector (t : ℝ) : Set Point :=
  polarCoord.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 t)

theorem volume_sector {t : ℝ} (htπ : t < Real.pi) :
    volume (sector t) = ENNReal.ofReal (t / 2) := by
  let s : Set Point := Ioc (0 : ℝ) 1 ×ˢ Icc 0 t
  have hs : MeasurableSet s := measurableSet_Ioc.prod measurableSet_Icc
  have htarget : s ⊆ polarCoord.target := by
    rw [polarCoord_target]
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, (neg_lt_zero.mpr Real.pi_pos).trans_le hθ.1, hθ.2.trans_lt htπ⟩
  have hsub : polarCoord.symm '' s ⊆ sector t :=
    Set.image_mono fun _ hp => ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩
  have hsuper : sector t ⊆ polarCoord.symm '' s ∪ {0} := by
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · right
      change 0 = r at h0
      subst r
      simp [polarCoord_symm_apply]
    · exact Or.inl ⟨(r, θ), ⟨⟨h0, hr.2⟩, hθ⟩, rfl⟩
  have hsame : volume (sector t) = volume (polarCoord.symm '' s) := by
    refine le_antisymm ((measure_mono hsuper).trans ?_) (measure_mono hsub)
    simpa only [measure_singleton, add_zero] using
      (measure_union_le (μ := (volume : Measure Point)) (polarCoord.symm '' s) {0})
  rw [hsame, ← setLIntegral_one]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (polarCoord.symm.injOn.mono htarget)]
  simp only [mul_one, det_fderivPolarCoordSymm]
  trans ∫⁻ p in s, ENNReal.ofReal p.1
  · apply setLIntegral_congr_fun hs
    intro p hp
    change ENNReal.ofReal |p.1| = ENNReal.ofReal p.1
    rw [abs_of_pos hp.1.1]
  change (∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ Icc 0 t, ENNReal.ofReal p.1
      ∂((volume : Measure ℝ).prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [setLIntegral_const, Real.volume_Icc, sub_zero]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hid : (∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r) = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num
    · exact continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
      exact hr.1.le
  rw [hid, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  ring

/-- Applying the indicated matrix to Cartesian coordinates scales area by
the absolute value of its determinant, including singular maps. -/
theorem volume_linearImage (a b c d : ℝ) (s : Set Point) :
    volume ((fun p : Point => (a*p.1 + b*p.2, c*p.1 + d*p.2)) '' s) =
      ENNReal.ofReal |a*d-b*c| * volume s := by
  let f := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a,b;c,d]
  have hf : ⇑f = (fun p : Point => (a*p.1 + b*p.2, c*p.1 + d*p.2)) := by
    funext p
    simp [f, Matrix.toLin_finTwoProd, smul_eq_mul]
  rw [← hf, Measure.addHaar_image_linearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]

theorem volume_scaled_sector {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htπ : t < Real.pi) :
    volume ((fun p : Point => (a*p.1, b*p.2)) '' sector t) =
      ENNReal.ofReal (a*b*t/2) := by
  have h := volume_linearImage a 0 0 b (sector t)
  rw [volume_sector htπ] at h
  simp only [zero_mul, add_zero, zero_add, sub_zero, abs_of_nonneg (mul_nonneg ha hb)] at h
  rw [← ENNReal.ofReal_mul (mul_nonneg ha hb)] at h
  convert h using 2
  ring

/-- The closed right triangle with vertices (0,0), (1,0), and (0,1). -/
def standardTriangle : Set Point :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem volume_standardTriangle : volume standardTriangle = ENNReal.ofReal (1 / 2) := by
  have hmeas : MeasurableSet standardTriangle := by
    exact (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  change ((volume : Measure ℝ).prod volume) standardTriangle = _
  rw [Measure.prod_apply hmeas]
  have hsection (x : ℝ) : volume (Prod.mk x ⁻¹' standardTriangle) =
      (Icc (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (1-r)) x := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have he : Prod.mk x ⁻¹' standardTriangle = Icc 0 (1-x) := by
        ext z
        change (0 ≤ x ∧ 0 ≤ z ∧ x + z ≤ 1) ↔ (0 ≤ z ∧ z ≤ 1-x)
        constructor
        · intro hz
          exact ⟨hz.2.1, by linarith [hz.2.2]⟩
        · intro hz
          exact ⟨hx.1, hz.1, by linarith [hz.2]⟩
      rw [he, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem hx]
      have he : Prod.mk x ⁻¹' standardTriangle = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hx ⟨hz.1, by linarith [hz.2.1, hz.2.2]⟩
      rw [he, measure_empty]
  simp_rw [hsection]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun x : ℝ => x)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_id]
    norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with r hr
    exact sub_nonneg.mpr hr.2

theorem volume_tangent_triangle {a b c d : ℝ} (hK : a^2 + b^2 = 1)
    (hL : c^2 + d^2 = 1) (hca : c^2 ≤ a^2) :
    volume ((fun p : Point => (a^2*p.1+c^2*p.2, b^2*p.1+d^2*p.2)) '' standardTriangle) =
      ENNReal.ofReal ((a^2-c^2)/2) := by
  rw [volume_linearImage, volume_standardTriangle]
  have hdet : a^2*d^2-c^2*b^2 = a^2-c^2 := by
    rw [show b^2 = 1-a^2 by linarith, show d^2 = 1-c^2 by linarith]
    ring
  rw [hdet, abs_of_nonneg (sub_nonneg.mpr hca), ← ENNReal.ofReal_mul (sub_nonneg.mpr hca)]
  congr 1
  ring

/-- A point between the two contact rays and below their supporting line
lies in the triangle generated by the contact points and the origin. -/
theorem mem_tangent_triangle {a b c d : ℝ} (hK : a^2 + b^2 = 1)
    (hL : c^2 + d^2 = 1) (hca : c^2 < a^2) {p : Point}
    (hbelow : c^2*p.2 ≤ d^2*p.1) (habove : b^2*p.1 ≤ a^2*p.2)
    (hsum : p.1+p.2 ≤ 1) :
    p ∈ ((fun x : Point => (a^2*x.1+c^2*x.2, b^2*x.1+d^2*x.2)) '' standardTriangle) := by
  let delta := a^2 - c^2
  have hdelta : 0 < delta := sub_pos.mpr hca
  have hdet : a^2*d^2-c^2*b^2 = delta := by
    rw [show b^2 = 1-a^2 by linarith, show d^2 = 1-c^2 by linarith]
    dsimp [delta]
    ring
  let u := (d^2*p.1-c^2*p.2) / delta
  let v := (a^2*p.2-b^2*p.1) / delta
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hbelow) hdelta.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr habove) hdelta.le
  have hx : a^2*u+c^2*v = p.1 := by
    dsimp [u,v]
    field_simp [hdelta.ne']
    linear_combination p.1 * hdet
  have hy : b^2*u+d^2*v = p.2 := by
    dsimp [u,v]
    field_simp [hdelta.ne']
    linear_combination p.2 * hdet
  have huv : u+v = p.1+p.2 := by
    linear_combination hx + hy - u * hK - v * hL
  exact ⟨(u,v), ⟨hu,hv,huv.le.trans hsum⟩, Prod.ext hx hy⟩

/-- A first-quadrant unit-disk point belongs to the sector when it is below
the ray at the opening angle. -/
theorem mem_sector_of_disk {t : ℝ} (ht : 0 ≤ t)
    {p : Point} (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2) (hdisk : p.1 ^ 2 + p.2 ^ 2 ≤ 1)
    (hbelow : Real.cos t * p.2 ≤ Real.sin t * p.1) : p ∈ sector t := by
  by_cases hp : p = 0
  · subst p
    exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, ht⟩⟩, by simp [polarCoord_symm_apply]⟩
  · have hsource : p ∈ polarCoord.source := by
      rw [polarCoord_source]
      rcases eq_or_lt_of_le hp₁ with hx | hx
      · right
        intro hy
        exact hp (Prod.ext hx.symm hy)
      · exact Or.inl hx
    let r := (polarCoord p).1
    let θ := (polarCoord p).2
    have hr : 0 < r := (polarCoord.map_source hsource).1
    have hr₁ : r ≤ 1 := by
      change Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ 1
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hdisk
    have hθ : 0 ≤ θ := Complex.arg_nonneg_iff.mpr (by simpa using hp₂)
    have hθ' : θ ≤ Real.pi / 2 :=
      Complex.arg_le_pi_div_two_iff.mpr (Or.inl (by simpa using hp₁))
    have hp' : (r * Real.cos θ, r * Real.sin θ) = p := polarCoord.left_inv hsource
    have hsin : Real.sin (θ-t) ≤ 0 := by
      have h := hbelow
      rw [← hp'] at h
      change Real.cos t * (r * Real.sin θ) ≤ Real.sin t * (r * Real.cos θ) at h
      rw [Real.sin_sub]
      nlinarith only [h, mul_pos hr (show 0 < (1 : ℝ) from zero_lt_one)]
    have hθt : θ ≤ t := by
      by_contra! h
      exact (not_lt_of_ge hsin) (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
        (by linarith [Real.pi_pos]))
    exact ⟨(r, θ), ⟨⟨hr.le, hr₁⟩, ⟨hθ, hθt⟩⟩, hp'⟩

noncomputable def lowerSector (t : ℝ) : Set Point :=
  (fun p : Point => (Real.cos t * p.1, Real.sin t * p.2)) '' sector t

noncomputable def upperSector (t : ℝ) : Set Point :=
  Prod.swap '' lowerSector (Real.pi / 2 - t)

theorem mem_lowerSector_zero {p : Point} (hx : p.1 ∈ Icc (0 : ℝ) 1)
    (hy : p.2 = 0) : p ∈ lowerSector 0 := by
  refine ⟨(p.1, 0), ⟨(p.1, 0), ⟨hx, ⟨le_rfl, le_rfl⟩⟩, ?_⟩, ?_⟩
  · simp [polarCoord_symm_apply]
  · exact Prod.ext (by simp) (by simpa using hy.symm)

theorem mem_upperSector_pi_div_two {p : Point} (hx : p.1 = 0)
    (hy : p.2 ∈ Icc (0 : ℝ) 1) : p ∈ upperSector (Real.pi / 2) := by
  rw [upperSector, sub_self]
  exact ⟨p.swap, mem_lowerSector_zero hy hx, rfl⟩

theorem mem_lowerSector {t : ℝ} (ht : 0 ≤ t)
    (hcos : 0 < Real.cos t) (hsin : 0 < Real.sin t) {p : Point}
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2)
    (hdisk : (p.1 / Real.cos t)^2 + (p.2 / Real.sin t)^2 ≤ 1)
    (hbelow : Real.cos t ^ 2 * p.2 ≤ Real.sin t ^ 2 * p.1) :
    p ∈ lowerSector t := by
  refine ⟨(p.1 / Real.cos t, p.2 / Real.sin t), mem_sector_of_disk ht
    (div_nonneg hp₁ hcos.le) (div_nonneg hp₂ hsin.le) hdisk ?_, ?_⟩
  · change Real.cos t * (p.2 / Real.sin t) ≤ Real.sin t * (p.1 / Real.cos t)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hsin hcos]
    nlinarith only [hbelow]
  · exact Prod.ext (by field_simp [hcos.ne']) (by field_simp [hsin.ne'])

theorem mem_upperSector {t : ℝ} (ht : t ≤ Real.pi / 2)
    (hcos : 0 < Real.cos t) (hsin : 0 < Real.sin t) {p : Point}
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2)
    (hdisk : (p.1 / Real.cos t)^2 + (p.2 / Real.sin t)^2 ≤ 1)
    (habove : Real.sin t ^ 2 * p.1 ≤ Real.cos t ^ 2 * p.2) :
    p ∈ upperSector t := by
  refine ⟨p.swap, mem_lowerSector (sub_nonneg.mpr ht) ?_ ?_ hp₂ hp₁ ?_ ?_, rfl⟩
  · rwa [Real.cos_pi_div_two_sub]
  · rwa [Real.sin_pi_div_two_sub]
  · simpa only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Prod.fst_swap,
      Prod.snd_swap, add_comm] using hdisk
  · simpa only [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Prod.fst_swap,
      Prod.snd_swap] using habove

theorem volume_lowerSector {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.pi / 2) :
    volume (lowerSector t) = ENNReal.ofReal (Real.cos t * Real.sin t * t / 2) :=
  volume_scaled_sector (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) ht')
    (Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos]))
    (by linarith [Real.pi_pos])

theorem volume_upperSector {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ Real.pi / 2) :
    volume (upperSector t) = ENNReal.ofReal (Real.cos t * Real.sin t * (Real.pi / 2 - t) / 2) := by
  have hswap (s : Set Point) : volume (Prod.swap '' s) = volume s := by
    simpa [Prod.swap] using volume_linearImage 0 1 1 0 s
  rw [upperSector, hswap, volume_lowerSector (by linarith) (by linarith),
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_comm (Real.sin t)]

end TwoQubitSectorArea
