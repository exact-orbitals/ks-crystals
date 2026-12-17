import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedKinetic

/-! # Transfer the first-letter kinetic terms from the bottom scalar law -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open TopZero
open private pair_part from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroAdjoint
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private source_test_pair from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeSource
open private integration_by_parts_x from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroFormTest
open private derivative_pair from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift
open private cut_test from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux
open private partial_commutator from ThermalCrystals.Ground.LiftChartCommutator
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "part" => twoHoleTheoremM_part
local notation "IdH" => ContinuousLinearMap.id ℝ H
local notation "Z" => Space n × Phys

private theorem letter_neg (φ : Space n → ℝ) (D : Phys → ℝ) (U : Z → ℂ) :
    TopZero.pair φ (-D) U = -TopZero.pair φ D U := by
  simp only [TopZero.pair,Pi.neg_apply,mul_neg,neg_smul,integral_neg]

private theorem letter_neg_left (D : Phys → ℝ) (φ : Space n → ℝ) (f : Phys × Space n → ℂ) :
    TopZero.pair (-D) φ f = -TopZero.pair D φ f := by
  simp only [TopZero.pair,Pi.neg_apply,neg_mul,neg_smul,integral_neg]

private theorem y_algebra (A B : Fin 3 → ℝ) :
    (1/2:ℝ) * ∑ i, A i = (1/2:ℝ) * ∑ i, (A i - 2 * B i) + ∑ i, B i := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The only required physical readout for either kinetic term is
dy k against the once-weighted value on the two test supports. -/
theorem m1_letter_transfer {U : Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (wy : HasMixedWeakGradientY U dy) (k : Fin 3) (mk : MemLp (dy k) 2 volume)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    {D : Phys → ℝ} (sd : ContDiff ℝ ∞ D) (cd : HasCompactSupport D)
    (V : Column n (Column 3 H)) (a : H)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport D → inner ℝ (V x y) a = (dy k (x,y)).re) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    (TopZero.pair φ (yTestDerivative k D) U).re =
      -inner ℝ (yProbe D (probe (H := Column 3 H) b V)) a := by
  intro b
  have shift : TopZero.pair (yTestDerivative k D) φ (fun z => U z.swap) =
      -TopZero.pair D φ (fun z => dy k z.swap) :=
    pair_part sd cd sx cx (mixedWeakY_swap wy) k
  have con : inner ℝ (yProbe D (probe (H := Column 3 H) b V)) a =
      (TopZero.pair D φ (fun z => dy k z.swap)).re :=
    topZero_contract_pair sd.continuous cd sx.continuous cx V a (fun z => dy k z.swap)
      (TopZero.pair_integrable sd.continuous cd sx.continuous cx (swap_lp mk)) (by
        filter_upwards [read] with x hx
        filter_upwards [hx] with y hy
        exact fun iy ix => hy ix iy)
  exact (congrArg Complex.re ((TopZero.pair_swap φ _ U).symm.trans shift)).trans
    ((Complex.neg_re _).trans (congrArg Neg.neg con.symm))

/-- This handles the mass terms including the shift by C. -/
theorem m1_letter_mass {U : Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (wy : HasMixedWeakGradientY U dy) (k : Fin 3) (mk : MemLp (dy k) 2 volume)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    («ω» : Cutoff 3) {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    (V : Column n (Column 3 H)) (a : H) (z : Column 3 H)
    (rep : ⇑z =ᵐ[volume] fun y => ψ y • a)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (V x y) a = (dy k (x,y)).re) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    (TopZero.pair φ (-yTestDerivative k (⇑«ω» * ψ)) U).re =
      inner ℝ (probe (H := Column 3 H) b ((tagCutMap «ω»).compLpL 2 volume V)) z := by
  intro b
  have sub : tsupport (⇑«ω» * ψ) ⊆ tsupport (⇑«ω») := tsupport_mul_subset_left
  have tr : (TopZero.pair φ (yTestDerivative k (⇑«ω» * ψ)) U).re =
      -inner ℝ (yProbe (⇑«ω» * ψ) (probe (H := Column 3 H) b V)) a :=
    m1_letter_transfer wy k mk sx cx («ω».contDiff.mul sy) cy.mul_left V a
      (read.mono fun _ hx => hx.mono fun _ h ix iy => h ix (sub iy))
  have rhs : inner ℝ (probe (H := Column 3 H) b ((tagCutMap (H := H) «ω»).compLpL 2 volume V)) z =
      inner ℝ (yProbe (⇑«ω» * ψ) (probe (H := Column 3 H) b V)) a :=
    (congrArg (fun t : Column 3 H => inner ℝ t z) (ColumnTransport.probe_map (tagCutMap (H := H) «ω») b V)).trans
      (source_test_pair «ω» _ z sy cy a rep)
  exact ((congrArg Complex.re (letter_neg φ _ U)).trans ((Complex.neg_re _).trans
    ((congrArg Neg.neg tr).trans (neg_neg _)))).trans rhs.symm

/-- Use φ = ∂ᵢα for the X kinetic pairing. The derivative is
moved to the test and back. No ∂X² or ∂X dy readout is needed. -/
theorem m1_letter_x {U : Z → ℂ} {dx : Fin n → Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (wx : HasMixedWeakGradientX U dx) (wy : HasMixedWeakGradientY U dy)
    (k : Fin 3) (mk : MemLp (dy k) 2 volume) (i : Fin n)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    («ω» : Cutoff 3) {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    (V : Column n (Column 3 H)) (a : H) (z : Column 3 H)
    (rep : ⇑z =ᵐ[volume] fun y => ψ y • a)
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (V x y) a = (dy k (x,y)).re)
    (J : E →L[ℝ] Column 3 H) (K : Column 3 H →L[ℝ] Column 3 H)
    (sym : K.toLinearMap.IsSymmetric) (w : energyGraph n J)
    (val : K.compLpL 2 volume (energyValue J w) = (tagCutMap «ω»).compLpL 2 volume V) :
    (TopZero.pair φ (-yTestDerivative k (⇑«ω» * ψ)) (dx i)).re =
      inner ℝ (∫ x, φ x • energyGradient J i w x) (K z) := by
  let D := yTestDerivative k (⇑«ω» * ψ)
  have sd := yTestDerivative_smooth k («ω».contDiff.mul sy)
  have cd : HasCompactSupport D :=
    (show HasCompactSupport (⇑«ω» * ψ) from cy.mul_left).fderiv_apply ℝ (yAxis k)
  have sx' := twoHoleTheoremM_part_smooth i sx
  have cx' : HasCompactSupport (part i φ) := cx.fderiv_apply ℝ _
  have mass := m1_letter_mass wy k mk sx' cx' «ω» sy cy V a z rep
    (read.mono fun _ hx => hx.mono fun _ h ix iy => h (twoHoleTheoremM_part_support i φ ix) iy)
  have b : MemLp (part i φ) 2 volume := sx'.continuous.memLp_of_hasCompactSupport cx'
  have ibp : (∫ x, φ x • energyGradient J i w x) =
      -(∫ x, part i φ x • energyValue J w x) := integration_by_parts_x (energyValue J w)
        (fun j => energyGradient J j w) (energyValue_gradient J w) φ sx cx i
  have shift : TopZero.pair (part i φ) D U = -TopZero.pair φ D (dx i) :=
    pair_part sx cx sd cd wx i
  have syK (v : Column 3 H) : inner ℝ v (K z) = inner ℝ (K v) z := (sym v z).symm
  have mass' : (TopZero.pair (part i φ) (-D) U).re =
      inner ℝ (probe (H := Column 3 H) b ((tagCutMap (H := H) «ω»).compLpL 2 volume V)) z := mass
  have m2 : (TopZero.pair (part i φ) D U).re =
      -inner ℝ (probe (H := Column 3 H) b ((tagCutMap (H := H) «ω»).compLpL 2 volume V)) z :=
    neg_eq_iff_eq_neg.mp (((Complex.neg_re _).symm.trans
      (congrArg Complex.re (letter_neg _ D U).symm)).trans mass')
  have pr : probe (H := Column 3 H) b ((tagCutMap (H := H) «ω»).compLpL 2 volume V) =
      K (probe (H := Column 3 H) b (energyValue J w)) :=
    (DFunLike.congr_arg (probe (H := Column 3 H) b) val.symm).trans
      (ColumnTransport.probe_map K b (energyValue J w))
  have pa : probe (H := Column 3 H) b (energyValue J w) = ∫ x, part i φ x • energyValue J w x :=
    probe_apply b _
  exact ((((congrArg Complex.re ((letter_neg φ D (dx i)).trans shift.symm)).trans m2).trans
      (congrArg (fun t : Column 3 H => -inner ℝ t z) pr)).trans
      (congrArg Neg.neg ((syK _).symm.trans (congrArg (fun t : Column 3 H => inner ℝ t (K z)) pa)))).trans
    ((inner_neg_left _ _).symm.trans (congrArg (fun t : Column 3 H => inner ℝ t (K z)) ibp.symm))

private theorem letter_receiver_axis {U : Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (wy : HasMixedWeakGradientY U dy) (k : Fin 3) (mk : MemLp (dy k) 2 volume) (i : Fin 3)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    {T : Phys → ℝ} (st : ContDiff ℝ ∞ T) (ct : HasCompactSupport T)
    (W : Column n (energyGraph 3 IdH)) (a : H) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let V := (energyValue (n := 3) IdH).compLpL 2 volume W
    (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport T → inner ℝ (V x y) a = (dy k (x,y)).re) →
    (TopZero.pair (part i (-yTestDerivative k T)) φ (fun z => dy i z.swap)).re =
      inner ℝ (energyGradient IdH i (probe (H := energyGraph 3 IdH) b W))
        (energyGradient IdH i (yGraphTest IdH T st ct a)) := by
  intro b V read
  let D := yTestDerivative i (yTestDerivative i T)
  have sd := yTestDerivative_smooth i (yTestDerivative_smooth i st)
  have cd : HasCompactSupport D := (ct.fderiv_apply ℝ (yAxis i)).fderiv_apply ℝ (yAxis i)
  have sub : tsupport D ⊆ tsupport T := (tsupport_fderiv_apply_subset ℝ (yAxis i)).trans
    (tsupport_fderiv_apply_subset ℝ (yAxis i))
  have h := m1_letter_transfer wy k mk sx cx sd cd V a
    (read.mono fun _ hx => hx.mono fun _ h ix iy => h ix (sub iy))
  let L := yTestDerivative i (yTestDerivative k T)
  have sl := yTestDerivative_smooth i (yTestDerivative_smooth k st)
  have cl : HasCompactSupport L := (ct.fderiv_apply ℝ (yAxis k)).fderiv_apply ℝ (yAxis i)
  have ibp : TopZero.pair (yTestDerivative i L) φ (fun z => U z.swap) =
      -TopZero.pair L φ (fun z => dy i z.swap) := pair_part sl cl sx cx (mixedWeakY_swap wy) i
  have reorder : yTestDerivative i L = yTestDerivative k D :=
    (yTestDerivative_reorder k i i st).symm
  have test : part i (-yTestDerivative k T) = -L := by
    funext y
    simp only [twoHoleTheoremM_part,L,yTestDerivative,fderiv_neg,neg_apply,
      Pi.neg_apply]
  have ibp2 : TopZero.pair φ (yTestDerivative k D) U = -TopZero.pair L φ (fun z => dy i z.swap) :=
    (TopZero.pair_swap φ (yTestDerivative k D) U).symm.trans
      ((congrArg (fun r : Phys → ℝ => TopZero.pair r φ (fun z => U z.swap)) reorder.symm).trans ibp)
  have eq : TopZero.pair (part i (-yTestDerivative k T)) φ (fun z => dy i z.swap) =
      TopZero.pair φ (yTestDerivative k D) U :=
    (congrArg (fun r : Phys → ℝ => TopZero.pair r φ (fun z => dy i z.swap)) test).trans
      ((letter_neg_left L φ _).trans ibp2.symm)
  let w0 := probe (H := energyGraph 3 IdH) b W
  have h' : (TopZero.pair φ (yTestDerivative k D) U).re =
      -inner ℝ (yProbe D (energyValue (n := 3) IdH w0)) a :=
    h.trans (congrArg (fun r : Column 3 H => -inner ℝ (yProbe D r) a)
      (ColumnTransport.probe_map (energyValue (n := 3) IdH) b W))
  have fst : yProbe D (energyValue (n := 3) IdH w0) =
      -yProbe (yTestDerivative i T) (energyGradient IdH i w0) :=
    yProbe_first (energyValue_gradient IdH w0) _ (yTestDerivative_smooth i st)
      (ct.fderiv_apply ℝ (yAxis i)) i
  exact ((congrArg Complex.re eq).trans h').trans
    ((congrArg (fun r : H => -inner ℝ r a) fst).trans ((congrArg Neg.neg (inner_neg_left _ _)).trans
      ((neg_neg _).trans (derivative_pair IdH i (energyGradient IdH i w0) T st ct a).symm)))

/-- The receiver kinetic term before localization is the kinetic
term of the localized measured row plus one chart error. This error
therefore occurs once with negative sign in the ordinary forcing. -/
theorem m1_letter_y {U : Z → ℂ} {dy : Fin 3 → Z → ℂ}
    (wy : HasMixedWeakGradientY U dy) (k : Fin 3) (mk : MemLp (dy k) 2 volume)
    {φ : Space n → ℝ} (sx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    («ω» : Cutoff 3) {ψ : Phys → ℝ} (sy : ContDiff ℝ ∞ ψ) (cy : HasCompactSupport ψ)
    (W : Column n (energyGraph 3 IdH)) (a : H) :
    let b : MemLp φ 2 volume := sx.continuous.memLp_of_hasCompactSupport cx
    let V := (energyValue (n := 3) IdH).compLpL 2 volume W
    let t := yGraphTest IdH ψ sy cy a
    let β := -yTestDerivative k (⇑«ω» * ψ)
    (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport φ → y ∈ tsupport (⇑«ω») → inner ℝ (V x y) a = (dy k (x,y)).re) →
    (1/2:ℝ) * (∑ i, (TopZero.pair (part i β) φ (fun z => dy i z.swap)).re) =
      (1/2:ℝ) * (∑ i, inner ℝ (energyGradient IdH i (cutEnergy IdH «ω» (probe (H := energyGraph 3 IdH) b W)))
        (energyGradient IdH i t)) +
      inner ℝ (probe (H := Column 3 H) b ((topZeroChartErrorMap IdH «ω»).compLpL 2 volume W))
        (energyValue (n := 3) IdH t) := by
  intro b V t β read
  have sub : tsupport (⇑«ω» * ψ) ⊆ tsupport (⇑«ω») := tsupport_mul_subset_left
  let w0 := probe (H := energyGraph 3 IdH) b W
  have tr (i : Fin 3) :
      (TopZero.pair (part i β) φ (fun z => dy i z.swap)).re =
        inner ℝ (energyGradient IdH i w0) (energyGradient IdH i (cutEnergy IdH «ω» t)) :=
    (letter_receiver_axis wy k mk i sx cx («ω».contDiff.mul sy) cy.mul_left W a
      (read.mono fun _ hx => hx.mono fun _ h ix iy => h ix (sub iy))).trans
      (congrArg (fun θ : energyGraph 3 IdH => inner ℝ (energyGradient IdH i w0) (energyGradient IdH i θ))
        (cut_test IdH (fun _ _ h => h) «ω» ψ sy cy a).symm)
  have err : inner ℝ (probe (H := Column 3 H) b ((topZeroChartErrorMap IdH «ω»).compLpL 2 volume W))
      (energyValue (n := 3) IdH t) = ∑ j, inner ℝ (cutColumn (cutDeriv j «ω») (energyGradient IdH j w0) +
        (1/2 : ℝ) • cutColumn (cutDeriv j (cutDeriv j «ω»)) (energyValue (n := 3) IdH w0))
          (energyValue (n := 3) IdH t) :=
    (congrArg (fun r : Column 3 H => inner ℝ r (energyValue (n := 3) IdH t))
      ((ColumnTransport.probe_map (topZeroChartErrorMap IdH «ω») b W).trans
        (topZeroChartErrorMap_apply IdH «ω» w0))).trans (sum_inner _ _ _)
  exact (congrArg (fun r => (1/2:ℝ) * r) (Finset.sum_congr rfl fun i _ => tr i)).trans
    ((y_algebra _ _).trans (congrArg₂ (fun r q => (1/2:ℝ) * r + q)
      (Finset.sum_congr rfl fun i _ => (partial_commutator IdH «ω» w0 t i).symm) err.symm))

end ThermalCrystals.Ground.LiftRegularity
