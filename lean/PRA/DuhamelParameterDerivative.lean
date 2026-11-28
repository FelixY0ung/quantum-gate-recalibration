import PRA.DuhamelIdentity

open Set MeasureTheory Filter Asymptotics
open scoped Topology
namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace A] in
theorem duhamel_integral_uniform_bound (U V : ℝ → A) (B : ℝ → E →L[ℝ] A)
    (h : E) (tau M L W : ℝ) (htau : 0 ≤ tau) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hU : ∀ s ∈ Icc (0 : ℝ) tau, ‖U s‖ ≤ M)
    (hB : ∀ s ∈ Icc (0 : ℝ) tau, ‖B s‖ ≤ L)
    (hV : ∀ s ∈ Icc (0 : ℝ) tau, ‖V s‖ ≤ W) :
    ‖∫ s in (0 : ℝ)..tau, U s * B s h * V s‖ ≤ tau * M * L * W * ‖h‖ := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := tau) (C := M * (L * ‖h‖) * W)
    (f := fun s => U s * B s h * V s) (by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) tau := by
        rw [Set.uIoc_of_le htau] at hs
        exact ⟨hs.1.le, hs.2⟩
      have hb := (B s).le_opNorm h |>.trans
        (mul_le_mul_of_nonneg_right (hB s hs') (norm_nonneg h))
      calc
        _ ≤ (‖U s‖ * ‖B s h‖) * ‖V s‖ :=
          (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg (V s)))
        _ ≤ (M * (L * ‖h‖)) * W :=
          mul_le_mul (mul_le_mul (hU s hs') hb (norm_nonneg (B s h)) hM)
            (hV s hs') (norm_nonneg (V s))
            (mul_nonneg hM (mul_nonneg hL (norm_nonneg h))))
  rw [sub_zero, abs_of_nonneg htau] at hh
  convert hh using 1
  ring

omit [CompleteSpace A] in
theorem variation_family_lipschitz (U : ℝ → ℝ → A) (V : E → ℝ → A)
    (B : ℝ → E →L[ℝ] A) (h : E) (T M L : ℝ)
    (_hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hvar : ∀ tau ∈ Icc (0 : ℝ) T,
      V h tau - V 0 tau = ∫ s in (0 : ℝ)..tau, U tau s * B s h * V h s)
    (hU : ∀ tau ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) tau, ‖U tau s‖ ≤ M)
    (hB : ∀ s ∈ Icc (0 : ℝ) T, ‖B s‖ ≤ L)
    (hV : ∀ s ∈ Icc (0 : ℝ) T, ‖V h s‖ ≤ M) :
    ∀ tau ∈ Icc (0 : ℝ) T, ‖V h tau - V 0 tau‖ ≤ T * M ^ 2 * L * ‖h‖ := by
  intro tau htau
  rw [hvar tau htau]
  have hb := duhamel_integral_uniform_bound (U tau) (V h) B h tau M L M
    htau.1 hM hL (hU tau htau)
    (fun s hs => hB s ⟨hs.1, hs.2.trans htau.2⟩)
    (fun s hs => hV s ⟨hs.1, hs.2.trans htau.2⟩)
  apply hb.trans
  have hn : 0 ≤ M * L * M * ‖h‖ := by positivity
  have hh := mul_le_mul_of_nonneg_right htau.2 hn
  convert hh using 1 <;> ring

omit [CompleteSpace A] in
theorem duhamel_endpoint_hasFDerivAt
    (U : ℝ → ℝ → A) (V : E → ℝ → A) (B : ℝ → E →L[ℝ] A) (D : E →L[ℝ] A)
    (T M L delta : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L) (hdelta : 0 < delta)
    (hvar : ∀ h : E, ‖h‖ < delta → ∀ tau ∈ Icc (0 : ℝ) T,
      V h tau - V 0 tau = ∫ s in (0 : ℝ)..tau, U tau s * B s h * V h s)
    (hU : ∀ tau ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) tau, ‖U tau s‖ ≤ M)
    (hB : ∀ s ∈ Icc (0 : ℝ) T, ‖B s‖ ≤ L)
    (hV : ∀ h : E, ‖h‖ < delta → ∀ s ∈ Icc (0 : ℝ) T, ‖V h s‖ ≤ M)
    (hI : ∀ h : E, ‖h‖ < delta →
      IntervalIntegrable (fun s => U T s * B s h * V h s) volume 0 T)
    (hDI : ∀ h : E, IntervalIntegrable (fun s => U T s * B s h * V 0 s) volume 0 T)
    (hD : ∀ h : E, D h = ∫ s in (0 : ℝ)..T, U T s * B s h * V 0 s) :
    HasFDerivAt (fun h => V h T) D 0 := by
  have hrem : ∀ h : E, ‖h‖ < delta →
      ‖V h T - V 0 T - D h‖ ≤ (T ^ 2 * M ^ 3 * L ^ 2) * ‖h‖ ^ 2 := by
    intro h hh
    have hlip := variation_family_lipschitz U V B h T M L hT hM hL (hvar h hh) hU hB (hV h hh)
    have he : V h T - V 0 T - D h =
        ∫ s in (0 : ℝ)..T, U T s * B s h * (V h s - V 0 s) := by
      rw [hvar h hh T ⟨hT, le_rfl⟩, hD h, ← intervalIntegral.integral_sub (hI h hh) (hDI h)]
      congr 1
      funext s
      rw [mul_sub]
    rw [he]
    have hb := duhamel_integral_uniform_bound (U T) (fun s => V h s - V 0 s) B h T M L
      (T * M ^ 2 * L * ‖h‖) hT hM hL (hU T ⟨hT, le_rfl⟩) hB hlip
    convert hb using 1
    ring
  have hbig : (fun h : E => V h T - V 0 T - D h) =O[𝓝 0] (fun h : E => ‖h‖ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound (T ^ 2 * M ^ 3 * L ^ 2)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hdelta] with h hh
    have hn : ‖h‖ < delta := by simpa using hh
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)] using hrem h hn
  have hsmall : (fun h : E => ‖h‖ ^ 2) =o[𝓝 0] (fun h : E => h) :=
    Asymptotics.isLittleO_norm_pow_id (by norm_num)
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  simpa only [zero_add] using hbig.trans_isLittleO hsmall

end
end PRA


open Set MeasureTheory
namespace PRA
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem piecewise_affine_variation (R V L B : ℝ → A) (grid : ℕ → ℝ) (N : ℕ) (tau : ℝ)
    (hfirst : grid 0 = 0) (hlast : grid N = tau)
    (hgrid : ∀ j < N, grid j ≤ grid (j + 1))
    (hRlast : R tau = 1) (hVfirst : V 0 = 1)
    (hR : ∀ j < N, ContinuousOn R (Icc (grid j) (grid (j + 1))))
    (hV : ∀ j < N, ContinuousOn V (Icc (grid j) (grid (j + 1))))
    (hdR : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), HasDerivAt R (-R s * L s) s)
    (hdV : ∀ j < N, ∀ s ∈ Ioo (grid j) (grid (j + 1)), HasDerivAt V ((L s + B s) * V s) s)
    (hI : ∀ j < N, IntervalIntegrable (fun s => R s * B s * V s) volume (grid j) (grid (j + 1))) :
    V tau - R 0 = ∫ s in (0 : ℝ)..tau, R s * B s * V s := by
  have hh := piecewise_duhamel_identity R V L (fun s => L s + B s) grid N
    hgrid hR hV hdR hdV (by
      intro j hj
      simpa only [add_sub_cancel_left] using hI j hj)
  simp only [add_sub_cancel_left] at hh
  rw [hfirst, hlast, hRlast, hVfirst, one_mul, mul_one] at hh
  exact hh

end
end PRA

namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem piecewise_evolution_parameter_derivative
    (U : ℝ → ℝ → A) (V : E → ℝ → A) (L : ℝ → A)
    (B : ℝ → E →L[ℝ] A) (D : E →L[ℝ] A)
    (T M C delta : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C) (hdelta : 0 < delta)
    (N : ℝ → ℕ) (grid : ℝ → ℕ → ℝ)
    (hfirst : ∀ tau ∈ Icc (0 : ℝ) T, grid tau 0 = 0)
    (hlast : ∀ tau ∈ Icc (0 : ℝ) T, grid tau (N tau) = tau)
    (hgrid : ∀ tau ∈ Icc (0 : ℝ) T, ∀ j < N tau, grid tau j ≤ grid tau (j + 1))
    (hUlast : ∀ tau ∈ Icc (0 : ℝ) T, U tau tau = 1)
    (hVfirst : ∀ h : E, ‖h‖ < delta → V h 0 = 1)
    (hUref : ∀ tau ∈ Icc (0 : ℝ) T, U tau 0 = V 0 tau)
    (hUcont : ∀ tau ∈ Icc (0 : ℝ) T, ∀ j < N tau,
      ContinuousOn (U tau) (Icc (grid tau j) (grid tau (j + 1))))
    (hVcont : ∀ h : E, ‖h‖ < delta → ∀ tau ∈ Icc (0 : ℝ) T, ∀ j < N tau,
      ContinuousOn (V h) (Icc (grid tau j) (grid tau (j + 1))))
    (hdU : ∀ tau ∈ Icc (0 : ℝ) T, ∀ j < N tau,
      ∀ s ∈ Ioo (grid tau j) (grid tau (j + 1)),
        HasDerivAt (U tau) (-U tau s * L s) s)
    (hdV : ∀ h : E, ‖h‖ < delta → ∀ tau ∈ Icc (0 : ℝ) T, ∀ j < N tau,
      ∀ s ∈ Ioo (grid tau j) (grid tau (j + 1)),
        HasDerivAt (V h) ((L s + B s h) * V h s) s)
    (hseg : ∀ h : E, ‖h‖ < delta → ∀ tau ∈ Icc (0 : ℝ) T, ∀ j < N tau,
      IntervalIntegrable (fun s => U tau s * B s h * V h s) volume
        (grid tau j) (grid tau (j + 1)))
    (hU : ∀ tau ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) tau, ‖U tau s‖ ≤ M)
    (hB : ∀ s ∈ Icc (0 : ℝ) T, ‖B s‖ ≤ C)
    (hV : ∀ h : E, ‖h‖ < delta → ∀ s ∈ Icc (0 : ℝ) T, ‖V h s‖ ≤ M)
    (hI : ∀ h : E, ‖h‖ < delta →
      IntervalIntegrable (fun s => U T s * B s h * V h s) volume 0 T)
    (hDI : ∀ h : E, IntervalIntegrable (fun s => U T s * B s h * V 0 s) volume 0 T)
    (hD : ∀ h : E, D h = ∫ s in (0 : ℝ)..T, U T s * B s h * V 0 s) :
    HasFDerivAt (fun h => V h T) D 0 := by
  refine duhamel_endpoint_hasFDerivAt U V B D T M C delta hT hM hC hdelta ?_
    hU hB hV hI hDI hD
  intro h hh tau htau
  have hv := piecewise_affine_variation (U tau) (V h) L (fun s => B s h) (grid tau) (N tau) tau
    (hfirst tau htau) (hlast tau htau) (hgrid tau htau) (hUlast tau htau)
    (hVfirst h hh) (hUcont tau htau) (hVcont h hh tau htau) (hdU tau htau)
    (hdV h hh tau htau) (hseg h hh tau htau)
  rwa [hUref tau htau] at hv

end
end PRA

namespace PRA
section
variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def duhamelResponseKernel (U V : ℝ → A) (B : ℝ → E →L[ℝ] A) (s : ℝ) : E →L[ℝ] A :=
  ((ContinuousLinearMap.mul ℝ A).flip (V s)).comp
    ((ContinuousLinearMap.mul ℝ A (U s)).comp (B s))

omit [CompleteSpace A] in
theorem duhamel_response_kernel_apply (U V : ℝ → A) (B : ℝ → E →L[ℝ] A) (s : ℝ) (h : E) :
    duhamelResponseKernel U V B s h = U s * B s h * V s := rfl

noncomputable def duhamelResponse (U V : ℝ → A) (B : ℝ → E →L[ℝ] A) (T : ℝ) : E →L[ℝ] A :=
  ∫ s in (0 : ℝ)..T, duhamelResponseKernel U V B s

omit [CompleteSpace A] in
theorem duhamel_response_integrable_apply (U V : ℝ → A) (B : ℝ → E →L[ℝ] A) (T : ℝ)
    (hI : IntervalIntegrable (duhamelResponseKernel U V B) volume 0 T) (h : E) :
    IntervalIntegrable (fun s => U s * B s h * V s) volume 0 T := by
  exact ⟨hI.1.apply_continuousLinearMap h, hI.2.apply_continuousLinearMap h⟩

omit [CompleteSpace A] in
theorem duhamel_response_apply (U V : ℝ → A) (B : ℝ → E →L[ℝ] A) (T : ℝ)
    (hI : IntervalIntegrable (duhamelResponseKernel U V B) volume 0 T) (h : E) :
    duhamelResponse U V B T h = ∫ s in (0 : ℝ)..T, U s * B s h * V s := by
  unfold duhamelResponse
  rw [ContinuousLinearMap.intervalIntegral_apply hI]
  rfl

omit [CompleteSpace A] in
theorem duhamel_endpoint_computed_response
    (U : ℝ → ℝ → A) (V : E → ℝ → A) (B : ℝ → E →L[ℝ] A)
    (T M C delta : ℝ) (hT : 0 ≤ T) (hM : 0 ≤ M) (hC : 0 ≤ C) (hdelta : 0 < delta)
    (hvar : ∀ h : E, ‖h‖ < delta → ∀ tau ∈ Icc (0 : ℝ) T,
      V h tau - V 0 tau = ∫ s in (0 : ℝ)..tau, U tau s * B s h * V h s)
    (hU : ∀ tau ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) tau, ‖U tau s‖ ≤ M)
    (hB : ∀ s ∈ Icc (0 : ℝ) T, ‖B s‖ ≤ C)
    (hV : ∀ h : E, ‖h‖ < delta → ∀ s ∈ Icc (0 : ℝ) T, ‖V h s‖ ≤ M)
    (hI : ∀ h : E, ‖h‖ < delta →
      IntervalIntegrable (fun s => U T s * B s h * V h s) volume 0 T)
    (hIK : IntervalIntegrable (duhamelResponseKernel (U T) (V 0) B) volume 0 T) :
    HasFDerivAt (fun h => V h T) (duhamelResponse (U T) (V 0) B T) 0 := by
  exact duhamel_endpoint_hasFDerivAt U V B _ T M C delta hT hM hC hdelta hvar hU hB hV hI
    (duhamel_response_integrable_apply _ _ _ T hIK) (duhamel_response_apply _ _ _ T hIK)

end
end PRA
