import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedRead
import ThermalCrystals.Ground.GenericAngularWeightedProjection

/-! Change the global kinetic representative without changing the
localized output section, the gate, its form representative or its cost. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open private bounded_radial_memLp radialMul from ThermalCrystals.Ground.GenericAngularWeightedProjection

local notation "μ" => (volume : Measure Phys)

variable {H Q : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny k : ℕ} {a δ : ℝ}
    {A : AngularEnergyFibre H Q ny}

private theorem radial_tail_comm (φ : ℝ → ℂ) (meas : Measurable φ) (unit : ∀ r, ‖φ r‖ ≤ 1)
    (k : ℕ) (u : Lp H 2 μ) :
    let M := radialMul (H := H) φ meas 1 unit
    M (angularTail k u) = angularTail k (M u) := by
  intro M
  have comm (d : ℕ) : M (angularProj d u) = angularProj d (M u) :=
    (angularProj_radial_smul d φ u (bounded_radial_memLp meas unit u)
      (bounded_radial_memLp meas unit _)).symm
  simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply, map_sub, map_sum, comm]

theorem physical_localized_tail_agree (k : ℕ) (J : H →L[ℂ] H) (χ : ℝ → ℝ)
    (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1) {u v : Lp H 2 μ}
    (same : ∀ᵐ x ∂μ, χ ‖x‖ • J (u x) = χ ‖x‖ • J (v x)) :
    localizedTail k u J χ =ᵐ[μ] localizedTail k v J χ := by
  let φ := fun r => (χ r : ℂ)
  have hm : Measurable φ := Complex.measurable_ofReal.comp meas
  have h1 : ∀ r, ‖φ r‖ ≤ 1 := fun r => by
    rw [show φ r = (χ r : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact unit r
  let M := radialMul (H := H) φ hm 1 h1
  have read (w : Lp H 2 μ) : ⇑(M w) =ᵐ[μ] fun x => φ ‖x‖ • w x :=
    (bounded_radial_memLp hm h1 w).coeFn_toLp
  have eq : M (J.compLp u) = M (J.compLp v) := by
    apply Lp.ext
    filter_upwards [read (J.compLp u), read (J.compLp v), J.coeFn_compLp u, J.coeFn_compLp v,
      same] with x hu hv hx hy hs
    simpa only [hu, hv, hx, hy, φ, Complex.coe_smul] using hs
  have comm (w : Lp H 2 μ) : M (J.compLp (angularTail k w)) = angularTail k (M (J.compLp w)) := by
    rw [← angularTail_compLp]
    exact radial_tail_comm φ hm h1 k (J.compLp w)
  have out : M (J.compLp (angularTail k u)) = M (J.compLp (angularTail k v)) := by
    rw [comm, comm, eq]
  have h := read (J.compLp (angularTail k u))
  rw [out] at h
  exact h.symm.trans (read (J.compLp (angularTail k v)))

private theorem section_change_input (D : AngularEnergySection A k a δ) (v : Lp H 2 μ)
    (same : D.bare =ᵐ[μ] localizedTail k v D.J D.χ) :
    ∃ D' : AngularEnergySection A k a δ, D'.u = v ∧ D'.J = D.J ∧ D'.χ = D.χ ∧
      D'.formRep = D.formRep ∧ D'.energy = D.energy := by
  have hw : D.weighted =ᵐ[μ] localizedTail k v D.J (fun r => angularWeight a δ r * D.χ r) := by
    filter_upwards [same] with x hx
    rw [D.weighted_eq, hx]
    simp only [localizedTail, Complex.coe_smul, smul_smul]
  let D' : AngularEnergySection A k a δ := {
    u := v
    J := D.J
    χ := D.χ
    dx := D.dx
    dy := D.dy
    formRep := D.formRep
    bare_mem := D.bare_mem.ae_eq same
    weighted_mem := D.weighted_mem.ae_eq hw
    dx_mem := D.dx_mem
    dy_mem := D.dy_mem
    form_mem := D.form_mem
    dx_weak := chartWeakGradient_congr_ae D.dx_weak hw (fun _ => .rfl)
    dy_weak i := by
      filter_upwards [hw, D.dy_weak i] with x hx hy
      rw [← hx]
      exact hy
    form_coe := by
      filter_upwards [D.form_coe, hw] with x hx hy
      exact hx.trans hy
  }
  have inv : D'.invEnergy = D.invEnergy := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    change D.weighted x = D'.weighted x at hx
    rw [hx]
  refine ⟨D', rfl, rfl, rfl, rfl, ?_⟩
  unfold AngularEnergySection.energy
  rw [inv] <;> rfl

/-- The same output pads and the same cap work for the new global
column. Only the unprojected equality inside χ J has to be proved. -/
theorem physical_transport_paid {u v : Lp H 2 μ} {J : H →L[ℂ] H} {χ : ℝ → ℝ}
    (meas : Measurable χ) (unit : ∀ r, |χ r| ≤ 1)
    (same : ∀ᵐ x ∂μ, χ ‖x‖ • J (u x) = χ ‖x‖ • J (v x))
    {form : Phys → Q} {K : ℝ}
    (paid : (secEnergySet A k a δ u J χ form).Nonempty ∧ secEnergy A k a δ u J χ form ≤ K) :
    (secEnergySet A k a δ v J χ form).Nonempty ∧ secEnergy A k a δ v J χ form ≤ K := by
  have sub : secEnergySet A k a δ u J χ form ⊆ secEnergySet A k a δ v J χ form := by
    rintro e ⟨D, hu, hj, hc, hf, he⟩
    have hbare : D.bare =ᵐ[μ] localizedTail k v D.J D.χ := by
      unfold AngularEnergySection.bare
      rw [hu, hj, hc]
      exact physical_localized_tail_agree k J χ meas unit same
    obtain ⟨d, hv, hJ, hχ, hform, hcost⟩ := section_change_input D v hbare
    exact ⟨d, hv, hJ.trans hj, hχ.trans hc, by rw [hform]; exact hf, hcost.trans he⟩
  exact ⟨paid.1.mono sub, (le_csInf paid.1 fun _ he => csInf_le secEnergySet_bddBelow (sub he)).trans paid.2⟩

end ThermalCrystals.Ground.ColumnEngine
