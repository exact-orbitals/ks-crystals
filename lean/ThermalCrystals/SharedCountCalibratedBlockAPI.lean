import ThermalCrystals.SharedCountCalibratedSeparableProof
import ThermalCrystals.CompressionTensor

/-!
# The block coordinates of the physical fermion space

`ExteriorMarginal.BlockAPI` asks for block coordinates of an antisymmetric space: for each
inside count `n` a product `tens n`, a block map `R n` and a partial inverse `B n`. This
file builds them for the physical fermion space from the antisymmetric region blocks of
`RegionBlockAsym` and shows that they satisfy `RegionBlockSpec`, the only hypothesis of the separable
trial of `SharedCountCalibratedSeparableProof`.

* `fermionSpace_eq_asymL2`: the fermion space is the antisymmetric `L²` of `RegionBlockAsym`.
* `regionBlockAPI`: for representative blocks `Jn n` with `|Jn n| = n`, the products
  `prodLp`, `R n = √C(N,n) · blockRestrict` and `B n = √C(N,n) · blockAntisymmetrize`.
* `regionBlockAPI_spec`: `RegionBlockSpec` for it.
* `CalibratedWindow.regionSeparableTrial`: the separable trial of a calibrated window in
  these coordinates.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks BlobBudget BlockTransport ExteriorMarginal

open private prodLp_mem_blockAsym card_insideCount_eq from ThermalCrystals.RegionBlockAsym

/-- **The fermion space is the antisymmetric `L²` of `RegionBlockAsym`.** -/
theorem fermionSpace_eq_asymL2 (S : Lattice) (N : ℕ) :
    FermionSpace S N = asymL2 (Fin N) (spaceSpinMeasure S) := by
  ext f
  refine ⟨fun hf => fermion_mem_asymL2 S hf, fun hf => ?_⟩
  rw [mem_fermionSpace]
  intro σ
  apply Lp.ext
  filter_upwards [fermionPerm_apply_ae σ f,
    (mem_asymL2 (Fin N) (spaceSpinMeasure S) f).mp hf σ,
    Lp.coeFn_smul (((Equiv.Perm.sign σ : ℤ) : ℂ)) f] with x h₁ h₂ h₃
  rw [h₁, h₃, Pi.smul_apply, smul_eq_mul]
  exact h₂

namespace BlockTransport

section CountSector
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]
variable (ν : Measure α) [SigmaFinite ν] {O : Set α}

local instance (J : Finset ι) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset ι) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-- A block sees nothing of a count sector with another count. -/
theorem blockRestrict_of_countSector (hO : MeasurableSet O) (J : Finset ι) {m : ℕ}
    (hm : J.card ≠ m) {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ countSector ν O m) :
    blockRestrict ν hO J f = 0 := by
  have h2 : ‖blockRestrict ν hO J f‖ ^ 2 = 0 := by
    rw [norm_blockRestrict_sq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_block_pi hO J),
      ae_restrict_of_ae ((mem_countSector ν m f).mp hf).2] with x hx hc
    have h0 : f x = 0 := by
      by_contra hne
      exact hm ((card_insideCount_eq O hx).symm.trans (hc hne))
    simp [h0]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

/-- An antisymmetric vector vanishes if, in every representative block, its restriction is
orthogonal to all products of antisymmetric vectors. -/
theorem eq_zero_of_inner_blockRestrict (hO : MeasurableSet O)
    (Jn : Fin (Fintype.card ι + 1) → Finset ι) (hJ : ∀ n, (Jn n).card = n)
    {f : Lp ℂ 2 (Measure.pi fun _ : ι => ν)} (hf : f ∈ asymL2 ι ν)
    (h : ∀ n (a : asymL2 (Ins (Jn n)) (ν.restrict O)) (b : asymL2 (Out (Jn n)) (ν.restrict Oᶜ)),
      inner ℂ (ProductHilbertBasis.prodLp (a : Lp ℂ 2 (insMeasure ν O (Jn n)))
        (b : Lp ℂ 2 (outMeasure ν O (Jn n)))) (blockRestrict ν hO (Jn n) f) = 0) : f = 0 := by
  classical
  choose κ ψ _ using fun n => exists_hilbertBasis ℂ (asymL2 (Ins (Jn n)) (ν.restrict O))
  choose ε η _ using fun n => exists_hilbertBasis ℂ (asymL2 (Out (Jn n)) (ν.restrict Oᶜ))
  let v : asymL2 ι ν := ⟨f, hf⟩
  have hcoef (p : Σ n, κ n × ε n) : inner ℂ (asymRegionBasis ν hO Jn hJ ψ η p) v = 0 := by
    have hp := inner_asymRegionBasis ν hO Jn hJ ψ η p hf
    rw [h p.1 (ψ p.1 p.2.1) (η p.1 p.2.2), mul_zero] at hp
    exact hp
  have hv : inner ℂ v v = 0 := by
    rw [← (asymRegionBasis ν hO Jn hJ ψ η).tsum_inner_mul_inner v v]
    simp only [hcoef, mul_zero, tsum_zero]
  have hz : v = 0 := inner_self_eq_zero.mp hv
  exact congrArg (Subtype.val : asymL2 ι ν → Lp ℂ 2 (Measure.pi fun _ : ι => ν)) hz

end CountSector

end BlockTransport

/-! ### The block API -/

section API
variable (S : Lattice) {U : Set Cell} (hU : MeasurableSet U) {N : ℕ}
  (Jn : Fin (N + 1) → Finset (Fin N)) (hJ : ∀ n, (Jn n).card = n)

local instance (J : Finset (Fin N)) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset (Fin N)) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-- The number of blocks with the inside labels of `Jn n` is positive. -/
theorem blockChoose_pos (n : Fin (N + 1)) :
    0 < ((Fintype.card (Fin N)).choose (Jn n).card : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (Finset.card_le_univ _))

/-- The normalization of the block map times itself. -/
theorem sqrt_blockChoose_mul_self (n : Fin (N + 1)) :
    (Real.sqrt ((Fintype.card (Fin N)).choose (Jn n).card) : ℂ) *
        (Real.sqrt ((Fintype.card (Fin N)).choose (Jn n).card) : ℂ) =
      ((Fintype.card (Fin N)).choose (Jn n).card : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (blockChoose_pos Jn n).le, Complex.ofReal_natCast]

/-- The product of an inside and an exterior vector, as a bilinear map. -/
def blockTens (n : Fin (N + 1)) :
    BlockIn S U Jn n →ₗ[ℂ] BlockOut S U Jn n →ₗ[ℂ] BlockProd S U Jn n :=
  LinearMap.mk₂ ℂ
    (fun a b => ProductHilbertBasis.prodLp
      (a : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
        (spaceSpinMeasure S).restrict (spinRegion U)))
      (b : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
        (spaceSpinMeasure S).restrict (spinRegion U)ᶜ)))
    (fun _ _ _ => ProductHilbertBasis.prodLp_add_left _ _ _)
    (fun _ _ _ => ProductHilbertBasis.prodLp_smul_left _ _ _)
    (fun _ _ _ => ProductHilbertBasis.prodLp_add_right _ _ _)
    (fun _ _ _ => ProductHilbertBasis.prodLp_smul_right _ _ _)

theorem blockTens_apply (n : Fin (N + 1)) (a : BlockIn S U Jn n) (b : BlockOut S U Jn n) :
    blockTens S Jn n a b = ProductHilbertBasis.prodLp
      (a : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
        (spaceSpinMeasure S).restrict (spinRegion U)))
      (b : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
        (spaceSpinMeasure S).restrict (spinRegion U)ᶜ)) := rfl

/-- The block map `√C(N,n) · blockRestrict` of the block `Jn n`. -/
def blockR (n : Fin (N + 1)) : SpaceSpinL2 S N →L[ℂ] BlockProd S U Jn n :=
  (Real.sqrt ((Fintype.card (Fin N)).choose (Jn n).card) : ℂ) •
    blockRestrict (spaceSpinMeasure S) (measurableSet_spinRegion hU) (Jn n)

/-- The partial inverse `√C(N,n) · blockAntisymmetrize` of the block `Jn n`. -/
def blockB (n : Fin (N + 1)) (F : BlockProd S U Jn n) : SpaceSpinL2 S N :=
  (Real.sqrt ((Fintype.card (Fin N)).choose (Jn n).card) : ℂ) •
    blockAntisymmetrize (spaceSpinMeasure S) (measurableSet_spinRegion hU) (Jn n) F

theorem blockR_apply (n : Fin (N + 1)) (x : SpaceSpinL2 S N) :
    blockR S hU Jn n x = (Real.sqrt ((Fintype.card (Fin N)).choose (Jn n).card) : ℂ) •
      blockRestrict (spaceSpinMeasure S) (measurableSet_spinRegion hU) (Jn n) x := rfl

/-- The partial inverse lands in the count sector of its block. -/
theorem blockB_mem_countSector (n : Fin (N + 1)) (F : BlockProd S U Jn n) :
    blockB S hU Jn n F ∈ countSector (spaceSpinMeasure S) (spinRegion U) (Jn n).card :=
  Submodule.smul_mem _ _
    (blockAntisymmetrize_mem (spaceSpinMeasure S) (measurableSet_spinRegion hU) (Jn n) F)

/-- The partial inverse lands in the fermion space. -/
theorem blockB_mem (n : Fin (N + 1)) (F : BlockProd S U Jn n) :
    blockB S hU Jn n F ∈ FermionSpace S N := by
  rw [fermionSpace_eq_asymL2]
  exact ((mem_countSector (spaceSpinMeasure S) _ _).mp (blockB_mem_countSector S hU Jn n F)).1

/-- The partial inverse is the adjoint of the block map on the fermion space. -/
theorem inner_blockB (n : Fin (N + 1)) (F : BlockProd S U Jn n) {x : SpaceSpinL2 S N}
    (hx : x ∈ FermionSpace S N) :
    inner ℂ (blockB S hU Jn n F) x = inner ℂ F (blockR S hU Jn n x) := by
  rw [blockR_apply, blockB, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_blockAntisymmetrize (spaceSpinMeasure S) (measurableSet_spinRegion hU) (Jn n) F
      (fermion_mem_asymL2 S hx)]

/-- The block map inverts the partial inverse on products of antisymmetric vectors. -/
theorem blockR_blockB (n : Fin (N + 1)) (a : BlockIn S U Jn n) (b : BlockOut S U Jn n) :
    blockR S hU Jn n (blockB S hU Jn n (blockTens S Jn n a b)) = blockTens S Jn n a b := by
  have hF : blockTens S Jn n a b ∈ blockAsym (spaceSpinMeasure S) (spinRegion U) (Jn n) :=
    prodLp_mem_blockAsym (spaceSpinMeasure S) (Jn n) a.2 b.2
  have hC : ((Fintype.card (Fin N)).choose (Jn n).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Finset.card_le_univ _)).ne'
  rw [blockR_apply, blockB, map_smul,
    blockRestrict_blockAntisymmetrize (spaceSpinMeasure S) (measurableSet_spinRegion hU) (Jn n) hF,
    smul_smul, smul_smul, sqrt_blockChoose_mul_self, mul_inv_cancel₀ hC, one_smul]

include hJ in
/-- The block map of another count kills the partial inverse. -/
theorem blockR_blockB_off (n n' : Fin (N + 1)) (h : n ≠ n') (F : BlockProd S U Jn n) :
    blockR S hU Jn n' (blockB S hU Jn n F) = 0 := by
  have hc : (Jn n').card ≠ (Jn n).card := by
    rw [hJ, hJ]
    exact fun e => h (Fin.ext e.symm)
  rw [blockR_apply, blockRestrict_of_countSector (spaceSpinMeasure S)
    (measurableSet_spinRegion hU) (Jn n') hc (blockB_mem_countSector S hU Jn n F), smul_zero]

include hJ in
/-- The blocks see every antisymmetric vector. -/
theorem blockR_complete {x : SpaceSpinL2 S N} (hx : x ∈ FermionSpace S N)
    (h : ∀ n (a : BlockIn S U Jn n) (b : BlockOut S U Jn n),
      inner ℂ (blockTens S Jn n a b) (blockR S hU Jn n x) = 0) : x = 0 := by
  have hN : Fintype.card (Fin N) + 1 = N + 1 := by rw [Fintype.card_fin]
  refine eq_zero_of_inner_blockRestrict (spaceSpinMeasure S) (measurableSet_spinRegion hU)
    (fun m => Jn (Fin.cast hN m)) (fun m => by rw [hJ, Fin.val_cast])
    (fermion_mem_asymL2 S hx) fun m a b => ?_
  have hp := h (Fin.cast hN m) a b
  rw [blockR_apply, blockTens_apply, inner_smul_right] at hp
  have hs : (Real.sqrt ((Fintype.card (Fin N)).choose (Jn (Fin.cast hN m)).card) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (blockChoose_pos Jn _)).ne'
  exact (mul_eq_zero.mp hp).resolve_left hs

/-- **The block coordinates of the physical fermion space**, for representative blocks
`Jn n` with `n` inside labels. -/
def regionBlockAPI :
    BlockAPI (FermionSpace S N) (BlockIn S U Jn) (BlockOut S U Jn) (BlockProd S U Jn) where
  tens := blockTens S Jn
  inner_tens _ _ _ _ _ := Compression.inner_prodLp _ _ _ _ _
  R := blockR S hU Jn
  B := blockB S hU Jn
  B_mem := blockB_mem S hU Jn
  adj n F _ hx := inner_blockB S hU Jn n F hx
  RB := blockR_blockB S hU Jn
  RB_off n n' h _ _ := blockR_blockB_off S hU Jn hJ n n' h _
  complete _ hx h := blockR_complete S hU Jn hJ hx h

/-- **The block coordinates are those of `RegionBlockAsym`.** -/
theorem regionBlockAPI_spec :
    RegionBlockSpec S U Jn (measurableSet_spinRegion hU) (regionBlockAPI S hU Jn hJ) where
  tens _ _ _ := rfl
  R _ _ := rfl

end API

/-! ### The separable trial of a calibrated window in these coordinates -/

/-- The first `n` of `N` labels. -/
def prefixBlock (N : ℕ) (n : Fin (N + 1)) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => (i : ℕ) < n

theorem card_prefixBlock (N : ℕ) (n : Fin (N + 1)) : (prefixBlock N n).card = n := by
  rw [prefixBlock, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.lt_succ_iff.mp n.2)

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

local instance (J : Finset (Fin w.D.N)) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset (Fin w.D.N)) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-- The block coordinates of the fermion space of a calibrated window, for the core region
and representative blocks `Jn`. -/
def regionAPI (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n) :
    BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn) (BlockOut w.D.S w.core Jn)
      (BlockProd w.D.S w.core Jn) :=
  regionBlockAPI w.D.S w.measurableSet_core Jn hJ

/-- **The calibrated window as a separable trial in the block coordinates of the physical
fermion space**: `op_form` and `T_marginal` with no hypothesis left. -/
def regionSeparableTrial (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N))
    (hJ : ∀ n, (Jn n).card = n) :
    SeparableTrial (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn) (BlockOut w.D.S w.core Jn)
      (BlockProd w.D.S w.core Jn) (w.regionAPI Jn hJ) w.op w.D.T w.D.p w.TrialPoint :=
  w.separableTrial Jn hJ (regionBlockAPI_spec w.D.S w.measurableSet_core Jn hJ)

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary
