module

public import ThermalCrystals.LocalCanonicalSignedPairs

/-! The interaction energy of the trial state for the periodic Green function, bounded by that of
its density plus a term of order `q / l`. -/

@[expose] public noncomputable section
open MeasureTheory Matrix Finset Set
namespace ThermalCrystals.Crowding
open CanonicalOccupations

/-- The sum of the periodized bumps is continuous, and its integral is the number of electrons. -/
theorem tagged_bump_density_data {u : Phys → ℝ} (hu : UnitBump u) (S : Lattice)
    {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (small : ∀ i, a i ≤ greenInjectivityRadius S)
    (y : Fin n → Phys) :
    let ρ := fun θ => ∑ i, periodizedSmear S (fun x => (bumpRoot u (a i) (y i) x)^2) θ
    Continuous ρ ∧ ∫ θ, ρ θ ∂cellMeasure S = n := by
  intro ρ
  let b := fun i θ => periodizedSmear S (fun x => (bumpRoot u (a i) (y i) x)^2) θ
  have eqn i θ := (cellWindowPair_density hu S (ha i) (small i) 1 (y i) 0 θ).symm
  have cb (i) : Continuous (b i) := by
    have p := cellWindowPair_smooth hu S (ha i) 1 (y i) 0
    simp_rw [show b i = _ from funext (eqn i)]
    exact ((continuous_of_isSmoothCell p.1).pow 2).add ((continuous_of_isSmoothCell p.2).pow 2)
  have mass (i) : (∫ θ, b i θ ∂cellMeasure S) = 1 := by
    simp_rw [show b i = _ from funext (eqn i)]
    exact cellWindowPair_mass hu S (ha i) (small i) 1 (y i) 0
  refine ⟨continuous_finsetSum univ fun i _ => cb i,?_⟩
  change (∫ θ, (∑ i, b i θ) ∂cellMeasure S) = _
  rw [integral_finsetSum univ fun i _ => (cb i).integrable_of_hasCompactSupport (.of_compactSpace _)]
  simp [mass]

/-- If the Green function is at least `-C`, the mean interaction energy is at most that of the
density plus `C q / 2`, where `q` is the number of electrons. -/
theorem SlaterMarginals.green_pair_energy {n d : ℕ} (S : Lattice)
    {rows : Fin d → Cell → ℝ} {p : Finset (Fin d) → ℝ} {ρ : Cell → ℝ}
    (M : SlaterMarginals (N:=n) S rows p ρ)
    (cρ : Continuous ρ) (mass : (∫ θ, ρ θ ∂cellMeasure S) = (n+2:ℝ))
    {G : Cell → ℝ} (green : IsPeriodicGreen S G) (C : ℝ) (floor : ∀ᵐ θ ∂μcell, -C ≤ G θ) :
    let μ := cellMeasure S
    let B := fun z : Cell × Cell => moment p (fun I => occupiedPair μ rows n I z.1 z.2)
    (∫ z, G (z.1-z.2)*B z ∂μ.prod μ)/2 ≤
      (∫ z, G (z.1-z.2)*(ρ z.1*ρ z.2) ∂μ.prod μ)/2 + C*(n+2:ℝ)/2 := by
  intro μ B
  obtain ⟨s,P,law,cont,orth,_,pair⟩ := M
  have eqn : P.prob=p := funext law
  have data := P.ordered_pair_mass S rows cont (fun I hi => (orth I hi).2)
  simp only [eqn] at data pair
  let : μ.IsAddRightInvariant := by dsimp [μ,cellMeasure,μcell]; infer_instance
  have move := measurePreserving_sub_prod μ μ
  have hG : Integrable G μ := green.1.smul_measure ENNReal.ofReal_ne_top
  have prod : Integrable (fun z : Cell × Cell => G (z.1-z.2)) (μ.prod μ) :=
    move.integrable_comp_of_integrable (hG.comp_fst μ)
  have fstQ : QuasiMeasurePreserving (Prod.fst : Cell × Cell → Cell) (μ.prod μ) μ :=
    Measure.quasiMeasurePreserving_fst
  have subQ : QuasiMeasurePreserving (fun z : Cell × Cell => z.1-z.2) (μ.prod μ) μ :=
    fstQ.comp move.quasiMeasurePreserving
  have floorμ : ∀ᵐ θ ∂μ, -C ≤ G θ := (ae_cellMeasure_iff S).mpr floor
  have lower := subQ.ae floorμ
  apply signed_pair_energy S ρ B _ C cρ data.1 mass _ (fun z => pair z.1 z.2) prod lower
  change (∫ z, B z ∂μ.prod μ) = (n+2:ℝ)*((n+2:ℝ)-1)
  rw [show (n+2:ℝ)-1 = n+1 by ring]
  exact data.2

/-- The Green function of the supercell of size `l` is at least `-C / l`, with `C` depending only
on the lattice. -/
theorem green_trial_pair_floor (Λ : Lattice) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
      IsPeriodicGreen (Λ.supercell l hl) G → ∀ᵐ θ ∂μcell, -(C/(l:ℝ)) ≤ G θ := by
  have hp : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  let δ := greenInjectivityRadius Λ / 8
  obtain ⟨g,hg,_,_⟩ := periodicGreen_exists Λ
  obtain ⟨_,C,hC,base⟩ := green_lower_scaled hg (δ:=δ) (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
  refine ⟨C,hC,?_⟩
  intro l hl G green
  obtain ⟨rep,sc,_⟩ := base l hl green
  let S := Λ.supercell l hl
  have null : μcell {(0:Cell)} = 0 := by
    unfold μcell
    rw [Measure.pi_singleton]
    apply Finset.prod_eq_zero (Finset.mem_univ (0:Fin 3))
    exact measure_singleton _
  filter_upwards [rep.ae_eq,show ∀ᵐ θ ∂μcell, θ ≠ (0:Cell) from by simpa [ae_iff] using null] with θ he ne
  obtain ⟨v,hv⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective θ
  have arg : greenProjection S (fromCoord S v) = θ := by
    change toCell (toCoord S (fromCoord S v)) = θ
    rw [toCoord_fromCoord]; exact hv
  have hs := (sc (fromCoord S v) (show greenProjection S _ ≠ 0 from arg ▸ ne)).2
  change -(C/(l:ℝ)) ≤ rep.value (greenProjection S (fromCoord S v)) at hs
  simpa only [arg,he] using hs

end ThermalCrystals.Crowding
