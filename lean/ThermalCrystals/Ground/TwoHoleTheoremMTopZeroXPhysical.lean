import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXRead

/-! # Contract the actual physical top word before testing the X graph -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity TopZero PhysicalBoundary
open private form_test_int from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWordTransfer
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {hN : M.q * l ^ 3 = n + 2}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {pad C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hN g X Y pad C}

local notation "K" => ColumnSpace' (Λ.supercell l hl) n
local notation "partX" => twoHoleTheoremM_part

private theorem real_read {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    (u v : T) : inner ℝ u v = (inner ℂ v u).re :=
  (real_inner_comm v u).trans (real_inner_eq_re_inner ℂ v u)

-- Polarization identifies the L² inner product with restriction of scalars.
private theorem x_column_real_inner (S : Lattice) (m : ℕ) (u v : ColumnSpace' S m) :
    @inner ℝ (ColumnSpace' S m)
      (MeasureTheory.L2.innerProductSpace (𝕜 := ℝ) : InnerProductSpace ℝ (ColumnSpace' S m)).toInner u v =
    @inner ℝ (ColumnSpace' S m) (InnerProductSpace.complexToReal (G := ColumnSpace' S m)).toInner u v := by
  let native : InnerProductSpace ℝ (ColumnSpace' S m) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (ColumnSpace' S m) := InnerProductSpace.complexToReal
  exact (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (ColumnSpace' S m) _ native u v).trans
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
      (ColumnSpace' S m) _ restricted u v).symm

variable {d : ℕ}
local notation "N" => (2 * d + 3)
local notation "P" => PartialWaveSpace d × Phys

-- Evaluate the L² row first, then transport only the applied operator.
private theorem x_form_apply_ae {k : ℕ} {T H : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : T →L[ℝ] H) (B₀ : Lp (T →L[ℝ] T) ⊤ (volume : Measure Phys))
    (op : Phys → T →L[ℝ] T) (hop : ⇑B₀ =ᵐ[volume] op)
    (U : Column 3 (energyGraph k I)) :
    ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (Space k)),
      topZero_x_form_action I B₀ U y x = op y (energyTransverse I (U y) x) := by
  filter_upwards [topZero_x_form_action_ae I B₀ U, hop] with y hy he
  let v : Column k T := energyTransverse I (U y)
  have row : topZero_x_form_action I B₀ U y =
      (B₀ y).compLpL 2 (volume : Measure (Space k)) v := hy
  have hop_y : B₀ y = op y := he
  filter_upwards [(B₀ y).coeFn_compLpL v] with x hx
  have lifted : topZero_x_form_action I B₀ U y x =
      ((B₀ y).compLpL 2 (volume : Measure (Space k)) v) x :=
    congrArg (fun z : Column k T => z x) row
  have applied : ((B₀ y).compLpL 2 (volume : Measure (Space k)) v) x = B₀ y (v x) := hx
  exact lifted.trans (applied.trans (congrArg (fun L : T →L[ℝ] T => L (v x)) hop_y))

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1900000 in
private theorem x_form_pair (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a)
    (θ : Q.Carrier) {ψ : PartialWaveSpace d → ℝ} {φ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (hy : tsupport φ ⊆ closedBall (0 : Phys) a)
    (W : P → Q.Carrier) (mw : MemLp W 2 volume)
    (U : Column 3 (energyGraph N (Q.evaluation.restrictScalars ℝ))) :
    let I := Q.evaluation.restrictScalars ℝ
    let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
    (∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)),
      x ∈ tsupport ψ → y ∈ tsupport φ → energyTransverse I (U y) x = W (x,y)) →
    inner ℝ (∫ x, ψ x • (probe b (topZero_x_form_action I (F.lp 0 Fin.elim0) U)) x) θ =
      (pair ψ φ (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z))).re := by
  intro I b read
  let B₀ := F.lp 0 Fin.elim0
  let P₀ := topZero_x_form_action I B₀ U
  let q := fun z : P => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z)
  have hq : Integrable (fun z => (ψ z.1 * φ z.2) • q z) := by
    let T := fun y => innerSL ℂ (F.op 0 Fin.elim0 y θ)
    have ct : Continuous T := (innerSL ℂ).continuous.comp
      ((F.continuous 0 Fin.elim0).clm_apply continuous_const)
    exact form_test_int (O := (univ : Set (PartialWaveSpace d)) ×ˢ tsupport φ)
      (MeasurableSet.univ.prod (isClosed_tsupport φ).measurableSet) (fun _ hz => hy hz.2)
      T ct hψ cψ hφ cφ (fun _ hz => ⟨mem_univ _, hz.2⟩) mw
  refine topZero_contract_pair hψ.continuous cψ hφ.continuous cφ P₀ θ q hq ?_
  have action := x_form_apply_ae (k := N) (T := Q.Carrier) (H := K) I B₀
    (F.op 0 Fin.elim0) (F.lp_ae 0 Fin.elim0) U
  filter_upwards [read, action] with y r e
  filter_upwards [r, e] with x rx ex
  intro ix iy
  have point : P₀ y x = F.op 0 Fin.elim0 y (W (x,y)) :=
    ex.trans (congrArg (fun z : Q.Carrier => F.op 0 Fin.elim0 y z) (rx ix iy))
  exact (congrArg (fun u : Q.Carrier => inner ℝ u θ) point).trans
    (m2_top_zero_word_real F ha θ (W (x,y)) y).symm

-- Read each physical row with the native real L² instance.
/-- Test a column whose fibres read a square-integrable field on the product of the two
supports. -/
private theorem x_column_pair {α : Space N → ℝ} {β : Phys → ℝ}
    (hα : Continuous α) (cα : HasCompactSupport α) (hβ : Continuous β) (cβ : HasCompactSupport β)
    (T : Column 3 (Column N K)) (θ : K) (f : P → K) (mf : MemLp f 2 volume)
    (read : ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)),
      x ∈ tsupport α → y ∈ tsupport β → T y x = f (x,y)) :
    let m : MemLp β 2 volume := hβ.memLp_of_hasCompactSupport cβ
    inner ℝ (∫ x, α x • (probe m T) x) θ = (pair α β (fun z => inner ℂ θ (f z))).re := by
  intro m
  refine @topZero_contract_pair N 3 K inferInstance (MeasureTheory.L2.innerProductSpace (𝕜 := ℝ))
    inferInstance α β hα cα hβ cβ T θ (fun z : P => inner ℂ θ (f z))
    (pair_integrable hα cα hβ cβ ((innerSL ℂ θ).comp_memLp' mf)) ?_
  filter_upwards [read] with y r
  filter_upwards [r] with x rx
  intro ix iy
  rw [rx ix iy]
  exact (x_column_real_inner (Λ.supercell l hl) n (f (x,y)) θ).trans (real_read (T := K) (f (x,y)) θ)

private theorem x_receiver_sum {ψ : Space N → ℝ} {φ : Phys → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (cψ : HasCompactSupport ψ)
    (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (dy : Fin 3 → P → K) (Y₁ : Fin 3 → Column 3 (Column N K)) (θ : Q.Carrier) :
    let I := Q.evaluation.restrictScalars ℝ
    (∀ j : Fin 3,
      let m : MemLp (partX j φ) 2 volume :=
        (twoHoleTheoremM_part_smooth j hφ).continuous.memLp_of_hasCompactSupport
          (cφ.fderiv_apply ℝ _)
      inner ℝ (∫ x, ψ x • (probe m (Y₁ j)) x) (I θ) =
        (pair ψ (partX j φ) (fun z => inner ℂ (I θ) (dy j z))).re) →
    inner ℝ (∫ x, ψ x • topZero_receiver_contraction hφ cφ Y₁ x) (I θ) =
      (1 / 2 : ℝ) * ∑ j, (pair ψ (partX j φ) (fun z => inner ℂ (I θ) (dy j z))).re := by
  intro I recvr
  have fy := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl (fun j _ => recvr j)
  exact (@topZero_receiver_contraction_pair N 3 K inferInstance (MeasureTheory.L2.innerProductSpace (𝕜 := ℝ)) inferInstance
    ψ hψ.continuous cψ φ hφ cφ Y₁ (I θ)).trans (congrArg (fun z : ℝ => (1 / 2 : ℝ) * z) fy)

-- Transport the assembled rows to the instance used by the contract.
private theorem x_contract_of_rows (A : Q.Carrier →L[ℝ] Q.Carrier) (Ω : Set (PartialWaveSpace d))
    (w : energyGraph N (Q.evaluation.restrictScalars ℝ)) (T : Column N Q.Carrier)
    (Z G : Column N K) :
    let I := Q.evaluation.restrictScalars ℝ
    (∀ (ψ : Space N → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∀ v : Q.Carrier, let θ := A (A v)
      inner ℝ (∫ x, ψ x • T x) θ +
        (1 / 2 : ℝ) * (∑ i, inner ℝ (∫ x, partX i ψ x • energyGradient I i w x) (I θ)) +
        inner ℝ (∫ x, ψ x • Z x) (I θ) =
        inner ℝ (∫ x, ψ x • G x) (I (A v))) →
    TopZeroXContract I A Ω w T Z G := by
  intro I rows ψ hψ cψ sub v θ
  let actual : InnerProductSpace ℝ K := inferInstance
  let native : InnerProductSpace ℝ K := MeasureTheory.L2.innerProductSpace
  have align (u z : K) : @inner ℝ K actual.toInner u z = @inner ℝ K native.toInner u z :=
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two K _ actual u z).trans
      (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two K _ native u z).symm
  let Xrow := fun i : Fin N => ∫ x, partX i ψ x • energyGradient I i w x
  have hx := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl
    (fun i _ => align (Xrow i) (I θ))
  have left := congrArg₂ (fun x y : ℝ =>
    inner ℝ (∫ z, ψ z • T z) θ + (1 / 2 : ℝ) * x + y)
    hx (align (∫ x, ψ x • Z x) (I θ))
  exact left.trans ((rows ψ hψ cψ sub v).trans (align (∫ x, ψ x • G x) (I (A v))).symm)

private theorem x_real_balance {k : ℕ} (a b : ℂ) (f : Fin k → ℂ) (g : Fin 3 → ℂ)
    (h : a + (1 / 2 : ℝ) • (∑ i, f i) + (1 / 2 : ℝ) • (∑ j, g j) = b) :
    a.re + (1 / 2 : ℝ) * (∑ i, (f i).re) + (1 / 2 : ℝ) * (∑ j, (g j).re) = b.re := by
  have e := congrArg Complex.reCLM h
  simp only [map_add, map_smul, map_sum, smul_eq_mul] at e
  exact e

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1900000 in
/-- Convert the last equality of the ordered physical test into the
fixed-receiver law. The readouts are required only on the chart used
by the two tests, including for the gradients. -/
theorem m2_top_zero_x_contract (F : PhysicalSecondTagFields Q a D B) (ha : 0 < a)
    (A : Q.Carrier →L[ℝ] Q.Carrier) (Ω : Set (PartialWaveSpace d))
    {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (hy : tsupport φ ⊆ closedBall (0 : Phys) a)
    (W : P → Q.Carrier) (dx : Fin N → P → K) (dy : Fin 3 → P → K) (rhs : P → K)
    (mw : MemLp W 2 volume) (mx : ∀ i, MemLp (dx i) 2 volume)
    (my : ∀ j, MemLp (dy j) 2 volume) (mg : MemLp rhs 2 volume)
    (U : Column 3 (energyGraph N (Q.evaluation.restrictScalars ℝ)))
    (Y₁ : Fin 3 → Column 3 (Column N K)) (G : Column 3 (Column N K)) :
    let I := Q.evaluation.restrictScalars ℝ
    let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
    (∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)),
      x ∈ Ω → y ∈ tsupport φ →
        energyTransverse I (U y) x = W (x,y) ∧
        (∀ i, energyGradient I i (U y) x = dx i (x,y)) ∧
        (∀ j, Y₁ j y x = dy j (x,y)) ∧ G y x = rhs (x,y)) →
    (∀ (v : Q.Carrier), let θ := A (A v)
      ∀ {ψ : PartialWaveSpace d → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        pair ψ φ (fun z => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z)) +
          (1 / 2 : ℝ) • (∑ i, pair (partX i ψ) φ (fun z => inner ℂ (I θ) (dx i z))) +
          (1 / 2 : ℝ) • (∑ j, pair ψ (partX j φ) (fun z => inner ℂ (I θ) (dy j z))) =
          pair ψ φ (fun z => inner ℂ (I (A v)) (rhs z))) →
    TopZeroXContract I A Ω (probe b U)
      (probe b (topZero_x_form_action I (F.lp 0 Fin.elim0) U))
      (topZero_receiver_contraction hφ cφ Y₁) (probe b G) := by
  intro I b read law
  refine x_contract_of_rows (d := d) (Q := Q) A Ω (probe b U)
    (probe b (topZero_x_form_action I (F.lp 0 Fin.elim0) U))
    (topZero_receiver_contraction hφ cφ Y₁) (probe b G) ?_
  intro ψ hψ cψ sub v θ
  let B₀ := F.lp 0 Fin.elim0
  let P₀ := topZero_x_form_action I B₀ U
  let q := fun z : P => inner ℂ (F.op 0 Fin.elim0 z.2 θ) (W z)
  have tr : inner ℝ (∫ x, ψ x • (probe b P₀) x) θ = (pair ψ φ q).re := by
    refine x_form_pair (d := d) F ha θ hψ cψ hφ cφ hy W mw U ?_
    filter_upwards [read] with y r
    filter_upwards [r] with x rx
    exact fun ix iy => (rx (sub ix) iy).1
  have grad (i : Fin N) :
      inner ℝ (∫ x, partX i ψ x • energyGradient I i (probe b U) x) (I θ) =
        (pair (partX i ψ) φ (fun z => inner ℂ (I θ) (dx i z))).re := by
    let L := energyGradient I i
    rw [(probe_fiber L b U).symm]
    refine x_column_pair (twoHoleTheoremM_part_smooth i hψ).continuous (cψ.fderiv_apply ℝ _)
      hφ.continuous cφ _ (I θ) (dx i) (mx i) ?_
    filter_upwards [read, L.coeFn_compLpL U] with y r e
    change L.compLpL 2 volume U y = L (U y) at e
    filter_upwards [r] with x rx
    intro ix iy
    rw [e]
    exact (rx (sub (twoHoleTheoremM_part_support i ψ ix)) iy).2.1 i
  have recvr (j : Fin 3) := x_column_pair hψ.continuous cψ
    (twoHoleTheoremM_part_smooth j hφ).continuous (cφ.fderiv_apply ℝ _) (Y₁ j) (I θ) (dy j) (my j)
    (by
      filter_upwards [read] with y r
      filter_upwards [r] with x rx
      exact fun ix iy => (rx (sub ix) (twoHoleTheoremM_part_support j φ iy)).2.2.1 j)
  have src := x_column_pair hψ.continuous cψ hφ.continuous cφ G (I (A v)) rhs mg (by
      filter_upwards [read] with y r
      filter_upwards [r] with x rx
      exact fun ix iy => (rx (sub ix) iy).2.2.2)
  have ry := x_receiver_sum (d := d) (Q := Q) hψ cψ hφ cφ dy Y₁ θ recvr
  have fx := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl (fun i _ => grad i)
  have tx := congrArg₂ (fun x y : ℝ => x + (1 / 2 : ℝ) * y) tr fx
  have eq := x_real_balance (k := N) (pair ψ φ q) (pair ψ φ (fun z => inner ℂ (I (A v)) (rhs z)))
    (fun i => pair (partX i ψ) φ (fun z => inner ℂ (I θ) (dx i z)))
    (fun j => pair ψ (partX j φ) (fun z => inner ℂ (I θ) (dy j z)))
    (law v hψ cψ sub)
  exact (congrArg₂ (fun x y : ℝ => x + y) tx ry).trans (eq.trans src.symm)

end ThermalCrystals.Ground.GroundCell
