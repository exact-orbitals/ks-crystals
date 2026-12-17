import ThermalCrystals.Ground.OneHoleResidualAnnularSphere
import ThermalCrystals.Ground.OneHoleResidualAnnularPlateau
import ThermalCrystals.Ground.LiftRealModeMass

/-! # The spectator commutator through one physical angular integral -/

noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary PhysicalSpectator Transport LiftRegularity
open private oneHole_ext_slices from ThermalCrystals.Ground.OneHoleFrozenForm

local notation "Ω" => sphere (0 : Phys) 1

private theorem angular_action {S : Lattice} {n : ℕ} {z : Cell} {w d : ℝ}
    (T : oneHoleExteriorGraph S n z w →L[ℂ] ColumnSpace S n)
    (act : ∀ v a σ, columnSlice (T v) a σ =
      commutatorSlice z d (oneHoleExteriorEmbed S n z w v) a σ)
    (j : SphIdx) (F C : Ω → ColumnSpace S n) (V : Ω → oneHoleExteriorGraph S n z w)
    (hf : Integrable F sphMeasure) (hv : Integrable V sphMeasure)
    (he : ∀ᵐ ω ∂sphMeasure, oneHoleExteriorEmbed S n z w (V ω) = oneHoleSmoothMask S n z w (F ω))
    (hc : ∀ᵐ ω ∂sphMeasure, ∀ a σ, columnSlice (C ω) a σ =
      commutatorSlice z d (oneHoleSmoothMask S n z w (F ω)) a σ) :
    ∃ v : oneHoleExteriorGraph S n z w,
      oneHoleExteriorEmbed S n z w v =
        oneHoleSmoothMask S n z w (∫ ω : Ω, Yk j ω • F ω ∂sphMeasure) ∧
      T v = ∫ ω : Ω, Yk j ω • C ω ∂sphMeasure := by
  let I := oneHoleExteriorEmbed S n z w
  let B := oneHoleSmoothMask S n z w
  have iv := integrable_Yk_smul j hv
  have eq : ∀ᵐ ω ∂sphMeasure, T (V ω) = C ω := by
    filter_upwards [he, hc] with ω h₁ h₂
    apply oneHole_ext_slices
    intro a σ
    rw [act, h₁, h₂]
  refine ⟨∫ ω : Ω, Yk j ω • V ω ∂sphMeasure, ?_, ?_⟩
  · refine (I.integral_comp_comm iv).symm.trans
      ((integral_congr_ae ?_).trans (B.integral_comp_comm (integrable_Yk_smul j hf)))
    filter_upwards [he] with ω hω
    exact (I.map_smul_of_tower (Yk j ω) (V ω)).trans
      ((congrArg (Yk j ω • ·) hω).trans (B.map_smul_of_tower (Yk j ω) (F ω)).symm)
  · refine (T.integral_comp_comm iv).symm.trans (integral_congr_ae ?_)
    filter_upwards [eq] with ω hω
    exact (T.map_smul_of_tower (Yk j ω) (V ω)).trans (congrArg (Yk j ω • ·) hω)

section

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem ae_angular_action (c : Phys) {δ : ℝ} (hδ : 0 < δ)
    {R : ℝ} {bc : Fin 3 → ℝ} (chart : ball c R ⊆ hardyChartRegion S bc)
    (k : ℕ) (a : Fin (2*k+1)) :
    let z := cellPoint S c
    let w := (δ/4)/(l:ℝ)
    let d := δ/(l:ℝ)
    let I := oneHoleExteriorEmbed S n z w
    let B := oneHoleSmoothMask S n z w
    ∀ T : oneHoleExteriorGraph S n z w →L[ℂ] ColumnSpace S n,
      (∀ v j σ, columnSlice (T v) j σ = commutatorSlice z d (I v) j σ) →
      ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r < R →
        ∃ v : oneHoleExteriorGraph S n z w, I v = B (oneHoleRadialMoment E c k a r) ∧
          T v = angCoeff ⟨k,a⟩ (oneHoleResidualCommutatorColumn E c δ) r := by
  intro z w d I B T act
  let G := fun (i : Fin n) (j : Fin 3) (x : Phys) =>
    E.levelColumn (fun p => hardySectorGradient S (E.cell.ψ p)
      (Fin.cast (particles_succ M hl).symm i.succ) j) (cellPoint S (c+x))
  have reg : ∀ᵐ x : Phys, ∀ b σ, sectorMemH1 S (columnSlice (E.chartColumn c x) b σ) := by
    filter_upwards [ae_chart_of_ae_cellMeasure E.ae_columnSlice_column c] with x hx b σ
    obtain ⟨h, _⟩ := (hx b σ).2
    exact h.memH1
  have grad : ∀ᵐ x : Phys, ∀ i j b σ, columnSlice (G i j x) b σ =
      hardySectorGradient S (columnSlice (E.chartColumn c x) b σ) i j :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_chart_of_ae_cellMeasure (ae_oneHoleResidual_slice_gradient E i j) c
  have ig : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ i j, r < R →
      Integrable (fun ω : Ω => G i j (r • (ω : Phys))) sphMeasure :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      sphere_mem chart (E.levelColumn_memLp (fun p => hardySectorGradient S (E.cell.ψ p)
        (Fin.cast (particles_succ M hl).symm i.succ) j))
  have dom := E.ae_oneHoleSmoothMask_chartColumn_formDomain c (δ := δ/4) (by positivity)
  filter_upwards [sphere_mem chart E.column_memLp, ig, ae_sphere_of_ae dom,
    ae_sphere_of_ae reg, ae_sphere_of_ae grad, ae_sphere_of_ae (raw_correction E c hδ)]
    with r hf hg hd h₁ hG hc hr
  let U := fun ω : Ω => E.chartColumn c (r • (ω : Phys))
  obtain ⟨V, hv, he⟩ := sphere_graph z w U
    (fun i j (ω : Ω) => G i j (r • (ω : Phys))) (hf hr) (fun i j => hg i j hr) hd h₁ hG
  exact angular_action (d := d) T act ⟨k,a⟩ U
    (fun ω : Ω => oneHoleResidualCommutatorColumn E c δ (r • (ω : Phys))) V (hf hr) hv he hc

/-- The gauge factor multiplies both angular outputs. The width of the input
profile is δ/4, while the source still differentiates the original δ mask. -/
theorem gauged_action (c : Phys) (Z : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {R : ℝ} {bc : Fin 3 → ℝ} (chart : ball c R ⊆ hardyChartRegion S bc)
    (k : ℕ) (a : Fin (2*k+1)) :
    let z := cellPoint S c
    let w := (δ/4)/(l:ℝ)
    let I := oneHoleExteriorEmbed S n z w
    ∀ T : oneHoleExteriorGraph S n z w →L[ℂ] ColumnSpace S n,
      (∀ v j σ, columnSlice (T v) j σ = commutatorSlice z (δ/(l:ℝ)) (I v) j σ) →
      ∀ᵐ X : PartialWaveSpace k, X ∈ ball 0 R → ∀ v : oneHoleExteriorGraph S n z w,
        I v = oneHoleMaskedLiftedProfile E c Z (δ/4) k a X →
        T v = oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ) X := by
  intro z w I T act
  filter_upwards [ae_lifted_radius k (ae_angular_action E c hδ chart k a T act)] with X hx hR v hv
  obtain ⟨u, hu, ht⟩ := hx (mem_ball_zero_iff.mp hR)
  let t := Real.exp (oneHoleCuspRate Z k * ‖X‖) * (‖X‖ ^ k)⁻¹
  have eq : v = t • u := by
    apply oneHoleExteriorEmbed_injective S n z w
    change I v = I (t • u)
    rw [hv, I.map_smul_of_tower, hu, oneHoleMaskedLiftedProfile, oneHoleLiftedProfile,
      ContinuousLinearMap.map_smul_of_tower]
  rw [eq, T.map_smul_of_tower, ht]
  <;> rfl

end

end ThermalCrystals.Ground.AnnularResidual
