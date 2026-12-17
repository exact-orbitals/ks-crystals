import ThermalCrystals.LocalizedGibbsTrial
import ThermalCrystals.TrialHartreeEnergy
import ThermalCrystals.SpinHartreeTrace
import ThermalCrystals.SlaterPotentialTrace

/-! # Bare configuration energy of the occupied physical spin determinant -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

private theorem reversed_cloud (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (a : Cell) :
    (∫ θ, G (a-θ)*smearedCharge S η X θ ∂cellMeasure S) = smearedPotential S G η X a := by
  simp only [smearedPotential,cellMeasure,integral_smul_measure]
  rw [← integral_sub_left_eq_self (fun t => G t * smearedCharge S η X (a-t)) μcell a]
  simp only [sub_sub_cancel]

private theorem row_weight {S : Lattice} {V : Cell → ℝ} (hV : Integrable V (cellMeasure S))
    (f : C(Cell,ℝ)) : Integrable (fun θ => V θ*f θ^2) (cellMeasure S) :=
  hV.mul_bdd (f.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun θ => (f^2).norm_coe_le_norm θ)

/-- The signed pair marginal for the occupied spin rows is bounded above
by the smooth direct energy, since every subtracted self energy is nonnegative. -/
theorem TrialBump.pair_marginal_le {Λ q l} (b : TrialBump Λ q) (hq : 0 < q) (hl : 1 ≤ l)
    (s : SectorSpin (q*l^3)) {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G) :
    let S := Λ.supercell l hl
    let X := clampedCharges (occupiedMotif Λ q hq) l hl
    let u := spinRow (b.rows hl) s
    (∫ z, ∫ y, G (z.1-y.1)*((∑ i, u i z^2)*(∑ i, u i y^2) - (∑ i, u i z*u i y)^2)
      ∂spaceSpinMeasure S ∂spaceSpinMeasure S) ≤
        ∫ θ, smearedCharge S b.cloud X θ*smearedPotential S G b.cloud X θ ∂cellMeasure S := by
  classical
  intro S X u
  let f := b.rows hl
  let E := (Fintype.equivFinOfCardEq (trialSites_card q l)).symm
  let cloud (i : Fin (q*l^3)) : List (ℝ × Cell) := [(1,toCell (trialCenter (E i)))]
  let P (i) : C(Cell,ℝ) := ⟨_,continuous_of_isSmoothCell (smearedPotential_contDiff S hG b.cloud (cloud i))⟩
  let W (a y : Cell) := G (a-y)
  have hW (a) : Integrable (W a) (cellMeasure S) :=
    (hG.1.comp_sub_left a).smul_measure ENNReal.ofReal_ne_top
  have sqn (i θ) : f i θ^2 = smearedCharge S b.cloud (cloud i) θ := by
    simpa only [f,rows,ContinuousMap.coe_mk,cloud,smearedCharge,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,one_mul,add_zero] using b.orbital_sq hq hl (E i) θ
  have potential (a i) : (∫ θ, W a θ*f i θ^2 ∂cellMeasure S) = P i a := by
    simp_rw [sqn]
    exact reversed_cloud S G b.cloud (cloud i) a
  have total (θ) : (∑ i, P i θ) = smearedPotential S G b.cloud X θ := by
    simp_rw [← potential]
    rw [← integral_finsetSum _ fun i _ => row_weight (hW θ) (f i)]
    simp only [← Finset.mul_sum,f,b.rows_density hq hl]
    exact reversed_cloud S G b.cloud X θ
  have diag (i) : 0 ≤ ∫ θ, P i θ*f i θ^2 ∂cellMeasure S := by
    simp_rw [sqn,mul_comm (P i _)]
    exact smooth_trial_pair_nonneg hG b.cloud (cloud i)
  have tr := spin_pair_test S f s W P hW potential (fun i j h => b.rows_disjoint hq hl h)
  change (∫ z, ∫ y, W z.1 y.1*_
    ∂spaceSpinMeasure S ∂spaceSpinMeasure S) ≤ _
  rw [tr]
  apply (sub_le_self _ (Finset.sum_nonneg fun i _ => diag i)).trans_eq
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by simp only [total,f,b.rows_density hq hl,mul_comm,S,X]

/-- The actual configuration-space expectation is bounded by the extensive
direct pairing minus the signed nuclear pairing on the very same orbitals. -/
theorem TrialBump.bare_configuration_le {Λ : Lattice} (M : NeutralMotif Λ) (b : TrialBump Λ M.q)
    {l : ℕ} (hl : 1 ≤ l) (s : SectorSpin (M.q*l^3)) {G : Cell → ℝ}
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) :
    let S := Λ.supercell l hl
    let u := continuousSectorLp S (localizedSlater (b.rows hl) s)
    let X := clampedCharges (occupiedMotif Λ M.q M.q_pos) l hl
    let ρ := smearedCharge S b.cloud X
    letI := M.fintypeSite
    (∫ x, coulomb M l hl G x * ‖u x‖^2 ∂fermionConfigMeasure S (M.q*l^3)) ≤
      (∫ θ, ρ θ * smearedPotential S G b.cloud X θ ∂cellMeasure S)/2 -
        ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a *
          ∫ θ, G (θ-toCell (toCoord S (M.nuclearPosition l j a)))*ρ θ ∂cellMeasure S := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let f := b.rows hl
  let v := spinRow f s
  let μ := fermionConfigMeasure S N
  let X := clampedCharges (occupiedMotif Λ M.q M.q_pos) l hl
  let ρ := smearedCharge S b.cloud X
  let R (j : Fin 3 → Fin l) (a : M.Site) := toCell (toCoord S (M.nuclearPosition l j a))
  let V (θ : Cell) := ∑ j, ∑ a, M.charge a*G (θ-R j a)
  let H (x : SectorConfig N) := ∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1-(x j).1)
  let A (x : SectorConfig N) := ∑ i, V (x i).1
  let B := localizedSlater f s
  let u := continuousSectorLp S B
  let D (x : SectorConfig N) := boxSlater v x^2
  have dval (x : SectorConfig N) : ‖B x‖^2 = D x := by
    change ‖(boxSlater v x : ℂ)‖^2 = _
    simp [D,Real.norm_eq_abs]
  let d : C(SectorConfig N,ℝ) := ⟨D,by
    rw [show D = (fun x => ‖B x‖^2) from funext (fun x => (dval x).symm)]
    exact B.continuous.norm.pow 2⟩
  have bounded (K : SectorConfig N → ℝ) (hk : MemLp K 2 μ) :
      Integrable (fun x => K x * D x) μ :=
    (hk.integrable (by norm_num)).mul_bdd d.continuous.aestronglyMeasurable (ae_of_all _ fun x => d.norm_coe_le_norm x)
  have hg := periodicGreen_memLp_two hG
  have hp (i j : Fin N) (hne : i ≠ j) : Integrable
      (fun x : SectorConfig N => G ((x i).1-(x j).1)*D x) μ :=
    bounded _ (green_pair_pullback_memLp_two S i j hne.symm hg)
  have hv (i : Fin N) : Integrable (fun x : SectorConfig N => V (x i).1*D x) μ :=
    bounded _ (memLp_finsetSum _ fun j _ => memLp_finsetSum _ fun a _ =>
      (green_nuclear_pullback_memLp_two S i (R j a) hg).const_mul (M.charge a))
  have vr (i) := (spinRow_continuous f s i).memLp_of_hasCompactSupport
    (μ:=spaceSpinMeasure S) (p:=2) (.of_compactSpace _)
  have orth := fun i j => spinRow_inner S f s i j (b.rows_orthonormal M.q_pos hl)
  have pair := signed_slater_pairs_all (spaceSpinMeasure S) v vr orth
    (fun z y => G (z.1-y.1)) hp
  have pairLe := pair.le.trans (b.pair_marginal_le M.q_pos hl s hG)
  have nuc := signed_slater_one_all (spaceSpinMeasure S) v vr orth (fun z => V z.1) hv
  have gL (j a) : Integrable (fun θ => G (θ-R j a)) (cellMeasure S) :=
    (hG.1.comp_sub_right (R j a)).smul_measure ENNReal.ofReal_ne_top
  have Vint : Integrable V (cellMeasure S) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => (gL j a).const_mul _
  have nattract : (∫ x, A x*D x ∂μ) = ∫ θ, V θ*ρ θ ∂cellMeasure S := by
    rw [show (∫ x, A x*D x ∂μ) = _ from nuc,spin_density_test S f s Vint]
    simp only [f,b.rows_density M.q_pos hl,ρ,X,S]
  let ρc : C(Cell,ℝ) := ⟨ρ,continuous_of_isSmoothCell (smearedCharge_smooth S b.cloud X)⟩
  have term (j a) : Integrable (fun θ => M.charge a*(G (θ-R j a)*ρ θ)) (cellMeasure S) :=
    ((gL j a).mul_bdd ρc.continuous.aestronglyMeasurable (ae_of_all _ fun θ => ρc.norm_coe_le_norm θ)).const_mul _
  have Vρ : (∫ θ, V θ*ρ θ ∂cellMeasure S) =
      ∑ j, ∑ a, M.charge a*(∫ θ, G (θ-R j a)*ρ θ ∂cellMeasure S) := by
    simp only [V,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => term j a]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun a _ => term j a)]
    simp only [integral_const_mul]
  have hpair : Integrable (fun x => H x*D x) μ := by
    simpa only [H,Finset.sum_mul] using integrable_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum (Finset.Iio i) (fun j hj => hp i j (Finset.mem_Iio.mp hj).ne'))
  have hatte : Integrable (fun x => A x*D x) μ := by
    simpa only [A,Finset.sum_mul] using integrable_finsetSum Finset.univ (fun i _ => hv i)
  have rep : ⇑u =ᵐ[μ] B := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ B
  have energy : (∫ x, coulomb M l hl G x * ‖u x‖^2 ∂μ) = (∫ x, H x*D x ∂μ) - ∫ x, A x*D x ∂μ := by
    rw [← integral_sub hpair hatte]
    apply integral_congr_ae
    filter_upwards [rep] with x hx
    rw [hx,dval]
    exact sub_mul (H x) (A x) (D x)
  change _ ≤ (∫ θ, ρ θ*smearedPotential S G b.cloud X θ ∂cellMeasure S)/2 - _
  rw [energy,nattract,Vρ]
  exact sub_le_sub_right (by linarith : (∫ x, H x*D x ∂μ) ≤
    (∫ θ, ρ θ*smearedPotential S G b.cloud X θ ∂cellMeasure S)/2) _

/-- A single upper coefficient controls the actual kinetic plus bare Coulomb
Rayleigh form for every supercell and every choice of occupied row spins. -/
theorem TrialBump.rayleigh_extensive {Λ : Lattice} (M : NeutralMotif Λ) (b : TrialBump Λ M.q) :
    ∃ K : ℝ, ∀ l (hl : 1 ≤ l) (s : SectorSpin (M.q*l^3)) (G : Cell → ℝ)
      (_ : IsPeriodicGreen (Λ.supercell l hl) G),
      let S := Λ.supercell l hl
      let u := continuousSectorLp S (localizedSlater (b.rows hl) s)
      (sectorKin S u u).re + (∫ x, coulomb M l hl G x * ‖u x‖^2 ∂fermionConfigMeasure S (M.q*l^3))
        ≤ K*(l:ℝ)^3 := by
  classical
  let _ := M.fintypeSite
  let T := occupiedMotif Λ M.q M.q_pos
  obtain ⟨G₁,h₁,_,_⟩ := periodicGreen_exists Λ
  let D := ∫ θ, smearedCharge Λ b.cloud (motifCharges T) θ *
    smearedPotential Λ G₁ b.cloud (motifCharges T) θ ∂cellMeasure Λ
  obtain ⟨K,kin⟩ := b.kinetic_extensive M.q_pos
  obtain ⟨A,att⟩ := trial_attraction_bound M T b.cloud h₁
  refine ⟨K+D/2+A, fun l hl s G hG => ?_⟩
  let S := Λ.supercell l hl
  let X := clampedCharges T l hl
  let ρ := smearedCharge S b.cloud X
  let u := continuousSectorLp S (localizedSlater (b.rows hl) s)
  let H := ∫ θ, ρ θ*smearedPotential S G b.cloud X θ ∂cellMeasure S
  let V := ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a *
    ∫ θ, G (θ-toCell (toCoord S (M.nuclearPosition l j a)))*ρ θ ∂cellMeasure S
  have pot := b.bare_configuration_le M hl s hG
  change (∫ x, coulomb M l hl G x * ‖u x‖^2 ∂fermionConfigMeasure S _) ≤ H/2-V at pot
  have fold : H=(l:ℝ)^3*D := clamped_coulomb_extensive T b.cloud l hl hG h₁
  have lower : -V ≤ A*(l:ℝ)^3 := (neg_le_abs V).trans (att l hl G hG)
  have k : (sectorKin S u u).re ≤ K*(l:ℝ)^3 := kin l hl s
  change (sectorKin S u u).re + _ ≤ _
  rw [fold] at pot
  linarith

/-- A volume-uniform Rayleigh upper bound and the partition lower bound
hold on the same normalized bounded H² vector in the requested trace. -/
theorem physical_gibbs_trial {Λ : Lattice} (M : NeutralMotif Λ) :
    ∃ (b : TrialBump Λ M.q) (K : ℝ), ∀ l (hl : 1 ≤ l) β (B : GibbsCell M β l hl),
      ∃ s : SectorSpin (M.q*l^3),
        let S := Λ.supercell l hl
        let u := continuousSectorLp S (localizedSlater (b.rows hl) s)
        let μ := fermionConfigMeasure S (M.q*l^3)
        let E := (sectorKin S u u).re + ∫ x, coulomb M l hl B.green x*‖u x‖^2 ∂μ
        u ∈ B.trace.space S ∧ ‖u‖ = 1 ∧ sectorMemH2 S u ∧ MemLp (⇑u) ∞ μ ∧
          E ≤ K*(l:ℝ)^3 ∧ ∀ c : ℝ, Real.exp (-β*(c+E)) ≤ canonicalPartition (B.levels.shift c) := by
  obtain ⟨b,trial⟩ := localized_gibbs_trial M
  obtain ⟨K,ext⟩ := b.rayleigh_extensive M
  refine ⟨b,K,fun l hl β B => ?_⟩
  obtain ⟨s,sector,unit,graph,bound,z⟩ := trial l hl β B
  exact ⟨s,sector,unit,graph,bound,ext l hl s B.green B.green_eq,z⟩

/-- The same clamped shift occurs on both sides of the exponential bound.
The electronic coefficient depends only on the fixed motif and lattice. -/
theorem physical_trial_partition {Λ : Lattice} (M : NeutralMotif Λ) :
    ∃ K : ℝ, ∀ l (hl : 1 ≤ l) β (_ : 0 < β) (B : GibbsCell M β l hl) (c : ℝ),
      Real.exp (-β*(c+K*(l:ℝ)^3)) ≤ canonicalPartition (B.levels.shift c) := by
  obtain ⟨_,K,h⟩ := physical_gibbs_trial M
  refine ⟨K,fun l hl β hβ B c => ?_⟩
  obtain ⟨_,_,_,_,_,energy,z⟩ := h l hl β B
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (add_le_add_right energy c) (neg_nonpos.mpr hβ.le))).trans (z c)

end ThermalCrystals.PhysicalBoundary
