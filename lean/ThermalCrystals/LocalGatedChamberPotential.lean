import ThermalCrystals.LocalGatedGreenWitness

/-! # Signed exterior and clamped-nuclear tests of the same selected marginals -/
noncomputable section
open MeasureTheory Finset Set
namespace ThermalCrystals.BlobBudget
open CanonicalOccupations

/-- Potential of the fixed exterior coordinates and the actual clamped motif
on the reference chamber whose inside labels precede its outside labels.
The two Green arguments follow their orientations in the Hamiltonian. -/
def chamberPotential {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (G : Cell → ℝ) {m : ℕ} (b : Fin m → Cell × Fin 2) (θ : Cell) : ℝ := by
  classical
  letI := M.fintypeSite
  let S := Λ.supercell l hl
  exact (∑ k, G ((b k).1-θ)) - ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
    M.charge a * G (θ-toCell (toCoord S (M.nuclearPosition l j a)))

/-- The actual spatial marginals of the active prepared law test all
interior interactions against the same outside coordinates and charges.
The proof expands the signed one-body terms with physical volume. -/
theorem SignedSlaterMarginals.chamber_potential {Λ : Lattice} (M : NeutralMotif Λ)
    {l : ℕ} (hl : 1 ≤ l) {G : Cell → ℝ} (green : IsPeriodicGreen (Λ.supercell l hl) G)
    {m n d : ℕ} (b : Fin m → Cell × Fin 2) {rows : Fin d → Cell → ℝ} {p : Finset (Fin d) → ℝ}
    {ρ : Cell → ℝ} {cost : ℝ} (W : SignedSlaterMarginals (n:=n) (Λ.supercell l hl) G cost rows p ρ)
    (cρ : Continuous ρ) :
    letI := M.fintypeSite
    let S := Λ.supercell l hl
    let μ := cellMeasure S
    let two := fun z : Cell × Cell => moment p (fun I => occupiedPair μ rows n I z.1 z.2)
    let one := fun θ => moment p (fun I => occupiedDensity μ rows (n+1) I θ)
    (∫ z : Cell × Cell, G (z.1-z.2)*two z ∂μ.prod μ)/2 +
      (∫ θ, chamberPotential M hl G b θ*one θ ∂μ) ≤
      (∫ z : Cell × Cell, G (z.1-z.2)*(ρ z.1*ρ z.2) ∂μ.prod μ)/2 +
      (∑ k, ∫ θ, G ((b k).1-θ)*ρ θ ∂μ) -
      (∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a *
        ∫ θ, G (θ-toCell (toCoord S (M.nuclearPosition l j a)))*ρ θ ∂μ) +
      cost*(n+2:ℝ)/2 := by
  classical
  letI := M.fintypeSite
  letI : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  letI : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  intro S μ two one
  obtain ⟨marg,pairs⟩ := W
  obtain ⟨_,P,law,_,_,density,_⟩ := marg
  have once : one=ρ := by
    exact funext fun θ => by simpa only [one,show P.prob=p from funext law] using density θ
  let outside := fun k θ => G ((b k).1-θ)*ρ θ
  let nuc := fun (j : Fin 3 → Fin l) a θ => G (θ-toCell (toCoord S (M.nuclearPosition l j a)))*ρ θ
  let dρ : C(Cell,ℝ) := ⟨ρ,cρ⟩
  have mulρ {v : Cell → ℝ} (hv : Integrable v μ) : Integrable (fun θ => v θ*ρ θ) μ :=
    hv.mul_bdd cρ.aestronglyMeasurable (ae_of_all _ fun θ => dρ.norm_coe_le_norm θ)
  have he k : Integrable (outside k) μ := mulρ ((green.1.comp_sub_left ((b k).1)).smul_measure ENNReal.ofReal_ne_top)
  have hn j a : Integrable (nuc j a) μ := mulρ ((green.1.comp_sub_right _).smul_measure ENNReal.ofReal_ne_top)
  have row θ : chamberPotential M hl G b θ*ρ θ =
      (∑ k, outside k θ) - ∑ j, ∑ a : M.Site, M.charge a*nuc j a θ := by
    simp only [chamberPotential,sub_mul,sum_mul,mul_assoc,outside,nuc]
    rfl
  rw [once]
  simp_rw [row]
  rw [integral_sub (integrable_finsetSum _ fun k _ => he k)
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => (hn j a).const_mul _),
    integral_finsetSum _ (fun k _ => he k),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun a _ => (hn j a).const_mul _)]
  simp_rw [integral_finsetSum _ (fun a _ => (hn _ a).const_mul _),integral_const_mul]
  dsimp only [outside,nuc] at *
  linarith only [pairs]

/-- Wherever the prescribed total density vanishes, every orbital in a
positive-weight mask vanishes pointwise. This gives the chamber support of
the selected determinant even at a rank change or a periodic face. -/
theorem SlaterMarginals.occupied_zero {S : Lattice} {n d : ℕ} {rows : Fin d → Cell → ℝ}
    {p : Finset (Fin d) → ℝ} {ρ : Cell → ℝ} (M : SlaterMarginals (N:=n) S rows p ρ)
    {I : Finset (Fin d)} (hp : 0 < p I) {j : Fin d} (hj : j ∈ I) {θ : Cell} (zero : ρ θ=0) :
    rows j θ=0 := by
  obtain ⟨s,P,law,cont,orth,one,_⟩ := M
  have pos := P.pos_of_mem (by rwa [law] : 0 < P.prob I) hj
  have hn i : 0 ≤ s i := by
    rw [← P.mean i]
    exact sum_nonneg fun J _ => mul_nonneg (P.nonneg J) (by simp [occupied]; split <;> norm_num)
  have hs := P.determinant_density_on_masks (cellMeasure S) rows
    (fun i => (cont i).memLp_of_hasCompactSupport (.of_compactSpace _)) (fun J hi => (orth J hi).2) θ
  rw [one,zero] at hs
  have le := single_le_sum (f:=fun i => s i*(rows i θ)^2)
    (fun i _ => mul_nonneg (hn i) (sq_nonneg _)) (mem_univ j)
  rw [← hs] at le
  have z : (rows j θ)^2 ≤ 0 := nonpos_of_mul_nonpos_right le pos
  nlinarith [sq_nonneg (rows j θ)]

/-- The positive-mask orbitals inherit the actual projected support of
the physical blob bank, including across a supercell face. -/
theorem SlaterMarginals.outside_physical_gate {S : Lattice} {n d : ℕ} {rows : Fin d → Cell → ℝ}
    {p : Finset (Fin d) → ℝ} {u : Phys → ℝ} (hu : UnitBlob u)
    (a : Fin (n+2) → ℝ) (ha : ∀ i, 0 < a i) (small : ∀ i, a i ≤ greenInjectivityRadius S)
    (y : Fin (n+2) → Phys) (D : Set Phys) (support : ∀ i, tsupport (blobRoot u (a i) (y i)) ⊆ D)
    (M : SlaterMarginals (N:=n) S rows p (fun θ => ∑ i, periodizedSmear S
      (fun x => (blobRoot u (a i) (y i) x)^2) θ)) {I : Finset (Fin d)} (hp : 0 < p I)
    {j : Fin d} (hj : j ∈ I) {θ : Cell} (hout : θ ∉ greenProjection S '' D) : rows j θ=0 := by
  apply M.occupied_zero hp hj
  apply Finset.sum_eq_zero
  intro i _
  rw [← cellWindowPair_density hu S (ha i) (small i) 1 (y i) 0 θ,
    cellWindowPair_outside S (a i) 1 (y i) 0 (support i) hout]
  norm_num

end ThermalCrystals.BlobBudget
