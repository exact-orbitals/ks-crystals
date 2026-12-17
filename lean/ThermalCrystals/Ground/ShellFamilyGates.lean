import ThermalCrystals.Ground.ShellGateJets
import ThermalCrystals.Ground.ShellGateJetsNormalized
import ThermalCrystals.Ground.ShellGeometry
import ThermalCrystals.Ground.ShellRadialGraph

/-! # The physical finite partition for empty-shell reinsertion

Every normalized gate uses the smooth count and radial exclusions evaluated at the actual
positions of all spectators. The core and the count bound hold pointwise, including at
collisions and periodic seams. -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.ShellSelection
open PhysicalBoundary RadialCountGate GateKinetic ShellExcision

private theorem rescale_ims {C A H k N b : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hk : 0 ≤ k) (hN : k ≤ N) :
    C*(A/b^2*k + H/b^2*(1+k)^2) ≤ C*(A+H)*(1+N)^2/b^2 := by
  have npos : 0 ≤ N := hk.trans hN
  have k1 : k ≤ (1+N)^2 := by nlinarith [sq_nonneg N]
  have k2 : (1+k)^2 ≤ (1+N)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    _ ≤ C*(A/b^2*(1+N)^2 + H/b^2*(1+N)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left k1 (div_nonneg ha (sq_nonneg b)))
        (mul_le_mul_of_nonneg_left k2 (div_nonneg hh (sq_nonneg b)))) hc
    _ = _ := by ring

/-- A uniform finite squared partition, with physical graph derivatives, for an embedded
receiver ball. Every active label specifies an empty radial core and a count-controlled
inverse shell width. -/
theorem physicalGates :
    ∃ C ≥ (0 : ℝ), ∀ (S : Lattice) (y : Phys) {b : ℝ}, 0 < b →
      2*b < greenInjectivityRadius S → ∀ n : ℕ,
      ∃ (χ : Index n → Rep n) (D : ∀ α, Derivatives S (χ α)),
        (∀ q, ∑ α, χ α q ^ 2 = 1) ∧
        (∀ α (σ : Equiv.Perm (Fin n)) q, χ α (q ∘ σ) = χ α q) ∧
        (∀ α (spin : Fin 2) q, (∃ l, q l ∈ shellPacketCore S (greenProjection S y) spin
          {v : Phys | |‖v‖ - radius b α.2| ≤ width b (shellCount α.1.val)/2}) → χ α q = 0) ∧
        (∀ α q, χ α q ≠ 0 →
          (shellCount α.1.val:ℝ) ≤ 16*(1+taggedCount (radialCoreBall S y (2*b)) q)) ∧
        ∀ q, (1/2:ℝ) * (∑ α, ∑ l, ∑ a, (D α).d l a q ^ 2) ≤
          C*(1+taggedCount (radialCoreBall S y (2*b)) q)^2/b^2 := by
  classical
  obtain ⟨A,hA,count⟩ := count_bounds
  obtain ⟨Hc,hHc,holes⟩ := hole_bounds
  obtain ⟨Cs,hCs,ims⟩ := normalized_ims_bound
  refine ⟨Cs*(A+Hc),mul_nonneg hCs (add_nonneg hA hHc),?_⟩
  intro S y b hb fit n
  obtain ⟨_,L,_,left,_⟩ := BlobBudget.windowGate_lift S y (by positivity : 0 ≤ 2*b) fit
  let P := physicalCountProfile S y hb
  let H (α : Index n) := hole S y hb α.2
  let k (q : SectorConfig n) := ∑ l, P.val (q l).1
  let cnt (q : SectorConfig n) := taggedCount (radialCoreBall S y (2*b)) q
  let hs (q : SectorConfig n) (α : Index n) (l : Fin n) := (H α).val (q l).1
  let dk (q : SectorConfig n) (l : Fin n) (a : Fin 3) := P.d a (q l).1
  let dh (q : SectorConfig n) (α : Index n) (l : Fin n) (a : Fin 3) := (H α).d a (q l).1
  let T (α : Index n) : Rep n := rawGate P (H α) α.1.val (shellCount α.1.val)
  let jet (α : Index n) : Derivatives S (T α) := rawGateJet P (H α) α.1.val (shellCount α.1.val)
  have cdata (q : SectorConfig n) : 0 ≤ k q ∧ k q ≤ n ∧ k q ≤ cnt q ∧
      (∑ l, ∑ a, dk q l a^2) ≤ A/b^2*k q := by
    simpa only [P,k,dk,cnt,profileCount_value] using count S y hb fit q
  have hdata (q : SectorConfig n) (α : Index n) (l : Fin n) :
      0 ≤ hs q α l ∧ hs q α l ≤ 1 ∧ (∑ a, dh q α l a^2) ≤
        (Hc/b^2)*(shellCount α.1.val:ℝ)^2*(1-(hs q α l)^2) :=
    holes S y hb fit α.2 (q l).1
  have box (q : SectorConfig n) (α : Index n) (l : Fin n) :
      0 ≤ hs q α l ∧ hs q α l ≤ 1 := ⟨(hdata q α l).1,(hdata q α l).2.1⟩
  have loss (q : SectorConfig n) (j : Window n) :
      ∑ l, ∑ i : Fin (shellCount j.val), (1-hs q ⟨j,i⟩ l ^2) ≤ k q :=
    Finset.sum_le_sum fun l _ => hole_deficit S y hb L left (shellCount j.val) (q l).1
  have rawVal (q : SectorConfig n) (α : Index n) : T α q = raw (k q) (hs q) α :=
    rawGate_indexed P H α q
  have rawJet (q : SectorConfig n) (l : Fin n) (a : Fin 3) (α : Index n) :
      (jet α).d l a q = rawD (k q) (hs q) (dk q) (dh q) α l a :=
    rawGateJet_indexed_d P H α l a q
  have pos (q : SectorConfig n) : 0 < ∑ α, T α q^2 := by
    simp_rw [rawVal]
    have h := raw_mass_lower (cdata q).1 (cdata q).2.1 (hs q) (box q) (loss q)
    linarith
  let χ := normalizedGate T pos
  let D := normalizedGateJet T jet pos
  have χval (q : SectorConfig n) (α : Index n) :
      χ α q = normalized (raw (k q) (hs q)) α := by
    simp only [χ,normalizedGate_apply,rawVal]
  refine ⟨χ,D,?_,?_,?_,?_,?_⟩
  · intro q
    simp only [χ,normalizedGate_apply]
    exact normalized_sq_sum _ (pos q)
  · intro α σ q
    have perm (β : Index n) : T β (q ∘ σ) = T β q :=
      rawGate_symmetric P (H β) β.1.val (shellCount β.1.val) σ q
    simp only [χ,normalizedGate_apply,perm]
  · intro α spin q occ
    obtain ⟨l,hl⟩ := occ
    rw [χval]
    exact normalized_raw_zero (k q) (hs q) α (l:=l) (hole_zero_on_core S y hb L left α.2 hl.2)
  · intro α q ha
    rw [χval] at ha
    exact (active_width (k q) (hs q) ha).trans (by linarith [(cdata q).2.2.1])
  · intro q
    have h := ims (cdata q).1 (cdata q).2.1 (hs q) (dk q) (dh q) (box q) (loss q)
      (mul_nonneg (div_nonneg hA (sq_nonneg b)) (cdata q).1) (div_nonneg hHc (sq_nonneg b))
      (cdata q).2.2.2 (fun α l => (hdata q α l).2.2)
    simp only [D,normalizedGateJet_d,rawVal,rawJet]
    apply le_trans _ (h.trans (rescale_ims hCs hA hHc (cdata q).1 (cdata q).2.2.1))
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

end ThermalCrystals.Ground.ShellSelection
