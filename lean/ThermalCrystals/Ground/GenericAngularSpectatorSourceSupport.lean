import ThermalCrystals.Ground.GenericAngularSpectatorSource

/-! # Support of the two physical spectator cutoff derivatives -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative
variable {S : Lattice} {n : ℕ} {g b : Rep n}

/-- Both physical derivative symbols vanish where the value of the mask
is locally constant along the relevant physical displacement. -/
theorem spectator_derivatives_flat (D : Derivatives S g) (i : Fin n) (j : Fin 3)
    (q : SectorConfig n) (c : ℝ)
    (eqn : (fun t : ℝ => g (sectorDisplace S (sectorAxis i j t) q)) =ᶠ[𝓝 0] fun _ => c) :
    D.d i j q=0 ∧ D.dd i j q=0 := by
  let line := fun t => sectorDisplace S (sectorAxis i j t) q
  have first (t : ℝ) : deriv (fun t => g (line t)) t = D.d i j (line t) := (D.first i j q t).deriv
  have h0 : (fun t : ℝ => D.d i j (line t)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [eqn.deriv] with t h
    simpa only [←first,deriv_const] using h
  have b := (D.second i j q 0).deriv
  change deriv (fun t => D.d i j (line t)) 0=D.dd i j (line 0) at b
  have e := h0.self_of_nhds
  change D.d i j (line 0)=0 at e
  have d : D.dd i j (line 0)=0 := b.symm.trans (h0.deriv_eq.trans (deriv_const _ _))
  simpa only [line,sectorDisplace_axis_zero] using And.intro e d

/-- Both symbols of the wide spectator source vanish wherever the inner mask is nonzero. -/
theorem spectator_derivatives_annul (D : Derivatives S g) (B : FirstDerivatives S b)
    (fix : ∀ q, g q*b q=b q) (i : Fin n) (j : Fin 3) (q : SectorConfig n) :
    b q * D.d i j q=0 ∧ b q * D.dd i j q=0 := by
  by_cases h : b q=0
  · simp [h]
  let line := fun t => sectorDisplace S (sectorAxis i j t) q
  have nz : b (line 0)≠0 := by simpa only [line,sectorDisplace_axis_zero] using h
  have cont : ContinuousAt (fun t => b (line t)) 0 := (B.first i j q 0).continuousAt
  have flat : (fun t => g (line t)) =ᶠ[𝓝 0] fun _ => 1 :=
    (cont.eventually_ne nz).mono fun t ne => (mul_eq_right₀ ne).mp (fix (line t))
  obtain ⟨one,two⟩ := spectator_derivatives_flat D i j q 1 flat
  simp only [one,two,mul_zero,and_self]

private theorem mul_annul (a b : Rep n) (h : ∀ q, a q*b q=0) (v : ColumnSpace' S n) :
    twoHoleColumnMult S a (twoHoleColumnMult S b v)=0 := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae a (twoHoleColumnMult S b v),twoHoleColumnMult_ae b v,
    Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=columnMeasure' S n)] with p ha hb hz
  rw [ha,hb,←mul_assoc,←Complex.ofReal_mul,h,hz]
  simp

/-- The commutator and all its tag translations pair to zero with an inner
spectator test already after a single factor of that mask. -/
theorem spectatorCommutator_annihilated (D : Derivatives S g) (B : FirstDerivatives S b)
    (fix : ∀ q, g q*b q=b q) (v : ExteriorTagJet S n) :
    twoHoleColumnMult S b (spectatorCommutator D v)=0 := by
  rw [spectatorCommutator_apply]
  simp only [map_smul,map_sum,map_add]
  have first i j := mul_annul (S:=S) b (D.d i j) (fun q => (spectator_derivatives_annul D B fix i j q).1)
  have second i j := mul_annul (S:=S) b (D.dd i j) (fun q => (spectator_derivatives_annul D B fix i j q).2)
  simp [first,second]

end ThermalCrystals.Ground
