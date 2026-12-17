import ThermalCrystals.Ground.OneHoleJetResidualBridge

/-! # The smooth increment multiplier of the one-hole residual

On the clear chart of the receiver the regular increment `oneHoleResidualIncrement` is the
smeared one-tag potential `normingRegularTag` minus its value at the centre. The smeared
potential is continuous in the spectators and smooth in the displacement, so for each
displacement it is a continuous spectator multiplier.

* `oneHoleIncrementRep`: the multiplier `q ↦ P_q(x) − P_q(0)` as a `Rep`.
* `continuous_oneHoleIncrementRep`: the multiplier depends continuously on `x`, in the sup
  norm of `Rep`.
* `oneHoleResidualIncrementColumn_eq_columnMult`: on the clear chart and for large cells, the
  increment column at every displacement is the masked chart column multiplied by this rep.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary SpectatorSymbol Transport GateKinetic
open private greenProjection_openQuotient greenProjection_add
  from ThermalCrystals.GreenLocalRepresentative
open private smear_lift_smooth from ThermalCrystals.Ground.NormingPhysicalTaylorSymbol

section
variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
local notation "S" => Λ.supercell l hl

/-- The smeared one-tag potential, pulled back to physical spectator coordinates, is jointly
smooth in the spectators and the displacement. -/
theorem normingRegularTag_lift_smooth {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys =>
      normingRegularTag M l hl G η (greenProjection S c) (fun i => greenProjection S (p.1 i)) p.2) := by
  let X := greenProjection S c
  have sm := smear_lift_smooth l hl hG η
  let := M.fintypeSite
  have electron (i : Fin n) : ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys =>
      smearPotential S G η.profile (greenProjection S (p.1 i) - (X + greenProjection S p.2))) := by
    have E (p : (Fin n → Phys) × Phys) : greenProjection S (p.1 i) - (X + greenProjection S p.2) =
        greenProjection S (p.1 i - (c + p.2)) := by
      rw [greenProjection_sub, greenProjection_add]
    simp_rw [E]
    exact sm.comp (((contDiff_apply ℝ _ i).comp contDiff_fst).sub (contDiff_const.add contDiff_snd))
  have ion (j : Fin 3 → Fin l) (t : M.Site) : ContDiff ℝ ∞ (fun p : (Fin n → Phys) × Phys =>
      M.charge t * smearPotential S G η.profile ((X + greenProjection S p.2) -
        nucleusCell M l hl j t)) := by
    obtain ⟨z, hz⟩ := (greenProjection_openQuotient S).surjective (nucleusCell M l hl j t)
    have E (p : (Fin n → Phys) × Phys) : (X + greenProjection S p.2) - nucleusCell M l hl j t =
        greenProjection S ((c + p.2) - z) := by
      rw [greenProjection_sub, greenProjection_add, hz]
    simp_rw [E]
    exact contDiff_const.mul (sm.comp ((contDiff_const.add contDiff_snd).sub contDiff_const))
  exact ((ContDiff.sum fun i _ => electron i).sub
    (ContDiff.sum fun j _ => ContDiff.sum fun t _ => ion j t)).add
      (contDiff_const.mul ((bare_smear_smooth hη).comp contDiff_snd))

/-- The smeared one-tag potential is jointly continuous in the spectator cells and the
displacement. -/
theorem continuous_normingRegularTag_uncurry {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (n : ℕ) :
    Continuous (fun p : (Fin n → Cell) × Phys =>
      normingRegularTag M l hl G η (greenProjection S c) p.1 p.2) := by
  let π : (Fin n → Phys) → (Fin n → Cell) := fun y k => greenProjection S (y k)
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.piMap fun _ => greenProjection_openQuotient S
  have hP : IsOpenQuotientMap (Prod.map π (id : Phys → Phys)) :=
    ⟨hπ.surjective.prodMap Function.surjective_id, hπ.continuous.prodMap continuous_id,
      hπ.isOpenMap.prodMap IsOpenMap.id⟩
  apply hP.continuous_comp_iff.mp
  exact (normingRegularTag_lift_smooth M l hl hG η hη c n).continuous

end

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The smeared increment, jointly in the displacement and the spectators. -/
def oneHoleIncrementFun (η : NeutralSmear) (c : Phys) (p : Phys × SectorConfig (spectators M l)) : ℝ :=
  normingRegularTag M l hl E.cell.green η (greenProjection (Λ.supercell l hl) c)
      (fun i => (p.2 i).1) p.1 -
    normingRegularTag M l hl E.cell.green η (greenProjection (Λ.supercell l hl) c)
      (fun i => (p.2 i).1) 0

theorem continuous_oneHoleIncrementFun (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) : Continuous (E.oneHoleIncrementFun η c) := by
  have h := continuous_normingRegularTag_uncurry M l hl E.cell.green_eq η hη c (spectators M l)
  have hq : Continuous (fun q : SectorConfig (spectators M l) => fun i => (q i).1) :=
    continuous_pi fun i => continuous_fst.comp (continuous_apply i)
  have h1 : Continuous (fun p : Phys × SectorConfig (spectators M l) =>
      ((fun i => (p.2 i).1 : Fin (spectators M l) → Cell), p.1)) :=
    (hq.comp continuous_snd).prodMk continuous_fst
  have h2 : Continuous (fun p : Phys × SectorConfig (spectators M l) =>
      ((fun i => (p.2 i).1 : Fin (spectators M l) → Cell), (0 : Phys))) :=
    (hq.comp continuous_snd).prodMk continuous_const
  let G := fun p : (Fin (spectators M l) → Cell) × Phys =>
    normingRegularTag M l hl E.cell.green η (greenProjection (Λ.supercell l hl) c) p.1 p.2
  have e : E.oneHoleIncrementFun η c = fun p => G ((fun i => (p.2 i).1), p.1) -
      G ((fun i => (p.2 i).1), 0) := rfl
  rw [e]
  exact (h.comp h1).sub (h.comp h2)

/-- The smeared increment at displacement `x` as a continuous spectator multiplier:
`q ↦ P_q(x) − P_q(0)`, with `P_q = normingRegularTag` at the receiver. -/
def oneHoleIncrementRep (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c x : Phys) :
    Rep (spectators M l) :=
  ⟨fun q => E.oneHoleIncrementFun η c (x, q),
    (E.continuous_oneHoleIncrementFun η hη c).comp (continuous_const.prodMk continuous_id)⟩

theorem oneHoleIncrementRep_apply (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c x : Phys) (q : SectorConfig (spectators M l)) :
    E.oneHoleIncrementRep η hη c x q =
      normingRegularTag M l hl E.cell.green η (greenProjection (Λ.supercell l hl) c)
        (fun i => (q i).1) x -
      normingRegularTag M l hl E.cell.green η (greenProjection (Λ.supercell l hl) c)
        (fun i => (q i).1) 0 := rfl

/-- The increment multiplier depends continuously on the displacement. -/
theorem continuous_oneHoleIncrementRep (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) : Continuous (fun x => E.oneHoleIncrementRep η hη c x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact E.continuous_oneHoleIncrementFun η hη c

/-- Each displacement derivative of the increment multiplier is a derivative of a smooth
function: the multiplier is smooth in the displacement for each spectator configuration. -/
theorem contDiff_oneHoleIncrementRep (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (q : SectorConfig (spectators M l)) :
    ContDiff ℝ ∞ (fun x => E.oneHoleIncrementRep η hη c x q) := by
  have h := normingRegularTag_smooth M l hl E.cell.green_eq η hη
    (greenProjection (Λ.supercell l hl) c) q
  show ContDiff ℝ ∞ (fun x => normingRegularTag M l hl E.cell.green η
      (greenProjection (Λ.supercell l hl) c) (fun i => (q i).1) x -
    normingRegularTag M l hl E.cell.green η (greenProjection (Λ.supercell l hl) c)
      (fun i => (q i).1) 0)
  exact h.sub contDiff_const

end GroundCell

/-- **The increment column as a multiplier.** On the clear chart and for large cells, the
increment column at every displacement `x` with `‖x‖ < r_obs + ρ` is the smooth-masked chart
column multiplied by the smooth increment rep. -/
theorem oneHoleResidualIncrementColumn_eq_columnMult {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) {δ : ℝ} (hδ : 0 < δ) {d_c : ℝ}
    (sep : ∀ p, crystalNucleus M p = c ∨ d_c ≤ ‖c - crystalNucleus M p‖)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ d_c) :
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (x : Phys),
      ‖x‖ < r_obs + ρ →
      oneHoleResidualIncrementColumn E g c δ x =
        columnMult (Λ.supercell l hl) (E.oneHoleIncrementRep η hη c x)
          (oneHoleSmoothMask (Λ.supercell l hl) (spectators M l) (cellPoint (Λ.supercell l hl) c)
            (δ / (l : ℝ)) (E.chartColumn c x)) := by
  have hρ0 : 0 < ρ := hη.radius_pos
  obtain ⟨Li, chart⟩ := oneHoleJet_clear_chart M c hδ sep hfit hclear
  refine ⟨Li, fun l hl hL E g x hx => ?_⟩
  let S := Λ.supercell l hl
  let n := spectators M l
  let v := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ)) (E.chartColumn c x)
  let rep := E.oneHoleIncrementRep η hη c x
  -- pointwise identification on the support of the mask
  have key : ∀ q : SectorConfig n, oneHoleSmoothRep (cellPoint S c) (δ / (l : ℝ)) n q ≠ 0 →
      oneHoleResidualIncrement E g c x q = rep q := by
    intro q hq
    obtain ⟨hinj, clearE, clearN⟩ := chart l hl hL q hq
    have hi : r_obs + ρ ≤ greenInjectivityRadius S := hinj.le
    have hρi : ρ < greenInjectivityRadius S := by linarith
    rw [oneHoleResidualIncrement_eq_oneTag]
    exact oneHoleJet_increment_eq_regularTag M l hl E.cell.green_eq g η hη hρi
      (greenProjection S c) q hi (by linarith) clearE clearN x hx
  have hae : (fun p : ColumnIndex n => (oneHoleResidualIncrement E g c x p.2.2 : ℂ) * v p) =ᵐ[columnMeasure S n]
      fun p => (rep p.2.2 : ℂ) * v p := by
    filter_upwards [oneHoleSmoothMask_coe S n (cellPoint S c) (δ / (l : ℝ)) (E.chartColumn c x)]
      with p hp
    by_cases h0 : oneHoleSmoothRep (cellPoint S c) (δ / (l : ℝ)) n p.2.2 = 0
    · have hv : v p = 0 := by
        change oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ)) (E.chartColumn c x) p = 0
        rw [hp]
        have : oneHoleSmoothSymbol (cellPoint S c) (δ / (l : ℝ)) n p = 0 := h0
        rw [this, Complex.ofReal_zero, zero_mul]
      rw [hv, mul_zero, mul_zero]
    · rw [key p.2.2 h0]
  have hmem : MemLp (fun p : ColumnIndex n => (oneHoleResidualIncrement E g c x p.2.2 : ℂ) * v p) 2
      (columnMeasure S n) :=
    (Lp.memLp (columnMult S rep v)).ae_eq ((columnMult_ae rep v).trans hae.symm)
  change curryL2 (columnMeasure S n) (fun x p =>
    (oneHoleResidualIncrement E g c x p.2.2 : ℂ) *
      oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ)) (E.chartColumn c x) p) x =
    columnMult S rep v
  rw [curryL2_of_memLp hmem]
  apply Lp.ext
  filter_upwards [hmem.coeFn_toLp, columnMult_ae rep v, hae] with p h1 h2 h3
  rw [h1, h2, ← h3]

end ThermalCrystals.Ground
