import ThermalCrystals.ClampedCoulombEnergy
import ThermalCrystals.OrientedWardIncrement
import ThermalCrystals.ElectronicKernelSampling
import ThermalCrystals.GibbsEigenstateEnergy
import ThermalCrystals.GibbsFieldHeatBound
import ThermalCrystals.GibbsNuclearFormCore

/-! The short-range remainder of the actual canonical Hamiltonian. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Convolution
namespace ThermalCrystals.PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

/-- The energy pairing of two smeared unit charges at reduced displacement d. -/
def smearPair (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (d : Cell) : ℝ :=
  ∫ θ, periodizedSmear S η.profile (θ-d) * smearedPotential S G η [(1,0)] θ ∂cellMeasure S

/-- The symmetric kernel used in an unordered Coulomb pair sum. -/
def symmetricSmearPair (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (d : Cell) : ℝ :=
  (smearPair S G η d + smearPair S G η (-d))/2

theorem smearPair_at_physical (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (v : Phys) :
    smearPair S G η (toCell (toCoord S v)) = restoredSelf S G η v := rfl

/-- The unordered kernel at a physical displacement is exactly the oriented
restored unit-source pairing used in the signed Ward work. -/
theorem symmetricSmearPair_at_physical (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (v : Phys) :
    symmetricSmearPair S G η (toCell (toCoord S v)) = restoredSelf S G η v := by
  have red : toCell (toCoord S (-v)) = -toCell (toCoord S v) := by
    have e : toCoord S (-v) = -toCoord S v := Matrix.mulVec_neg _ _
    rw [e]
    rfl
  have cosEven (n : Fin 3 → ℤ) :
      Real.cos (∑ i, S.momentum 0 n i * (-v) i) = Real.cos (∑ i, S.momentum 0 n i * v i) := by
    simp only [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib, Real.cos_neg]
  have hdrop : spectralSelfDrop S η (-v) = spectralSelfDrop S η v := by
    unfold spectralSelfDrop
    apply tsum_congr
    intro n
    change _ * ((1 - Real.cos (∑ i, S.momentum 0 n i * (-v) i)) / _) =
      _ * ((1 - Real.cos (∑ i, S.momentum 0 n i * v i)) / _)
    rw [cosEven]
  have e := restoredSelf_drop S hG η (-v)
  rw [hdrop, ← restoredSelf_drop S hG η v] at e
  rw [symmetricSmearPair, ← red, smearPair_at_physical, smearPair_at_physical]
  linarith

private lemma reduced_sub (S : Lattice) (v r : Phys) :
    toCell (toCoord S (v-r)) = toCell (toCoord S v) - toCell (toCoord S r) := by
  have e : toCoord S (v-r) = toCoord S v - toCoord S r := Matrix.mulVec_sub _ _ _
  rw [e]
  rfl

/-- Folding one physical convolution against an arbitrary integrable periodic
Green representative gives the actual singleton potential throughout the cell. -/
private theorem smear_singleton_convolution (S : Lattice) {G : Cell → ℝ} (hG : Integrable G μcell)
    (η : NeutralSmear) (v : Phys) :
    (η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] S.lift G) v =
      smearedPotential S G η [(1,0)] (toCell (toCoord S v)) := by
  let q := toCell (toCoord S v)
  change (∫ r, η.profile r * G (toCell (toCoord S (v-r)))) = _
  simp only [reduced_sub]
  change (∫ r, η.profile r * G (q-toCell (toCoord S r))) = _
  rw [periodized_probe_pair S η (hG.comp_sub_left q)]
  have hf : smearedPotential S G η [(1,0)] q =
      ∫ θ, G θ * periodizedSmear S η.profile (q-θ) ∂cellMeasure S := by
    simp [smearedPotential, smearedCharge]
  rw [hf, cellMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [← integral_sub_left_eq_self (fun t => G t * periodizedSmear S η.profile (q-t)) μcell q]
  simp only [sub_sub_cancel, mul_comm]

/-- Pointwise identification with the Euclidean double-smear convolution in
the short-kernel split, including the origin. The Green input may be any
integrable periodic representative satisfying the weak Poisson identity. -/
theorem symmetricSmearPair_eq_double_convolution (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (v : Phys) :
    symmetricSmearPair S G η (toCell (toCoord S v)) =
      ((η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] S.lift G) v := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hloc : LocallyIntegrable (S.lift G) volume :=
    locallyIntegrable_lift_of_cell S (hG.1.smul_measure ENNReal.ofReal_ne_top)
  have hη := η.smooth.continuous
  have normc : HasCompactSupport (fun x => ‖η.profile x‖) := η.compact.norm
  have hnloc : LocallyIntegrable (fun x => ‖S.lift G x‖) volume := fun x => (hloc x).norm
  have cont := normc.continuous_convolution_left L hη.norm hnloc
  have assoc := convolution_assoc (μ := (volume : Measure Phys)) (ν := (volume : Measure Phys)) L L L L (fun x y z => mul_assoc x y z)
    hη.aestronglyMeasurable hη.aestronglyMeasurable hloc.aestronglyMeasurable
    (ae_of_all _ (η.compact.convolutionExists_left L hη hη.locallyIntegrable))
    (ae_of_all _ (normc.convolutionExists_left L hη.norm hnloc))
    (normc.convolutionExists_left L hη.norm cont.locallyIntegrable v)
  rw [symmetricSmearPair_at_physical S hG, assoc]
  have hh := singleton_chart_probe S hG η 0 v
  simp only [sub_zero] at hh
  rw [← hh]
  change (∫ t : Phys, η.profile (t-v) * smearedPotential S G η [(1,0)] (toCell (toCoord S t))) = _
  rw [← integral_sub_left_eq_self
    (fun t : Phys => η.profile (t-v) * smearedPotential S G η [(1,0)] (toCell (toCoord S t))) volume v]
  apply integral_congr_ae
  filter_upwards with r
  change η.profile (v-r-v) * smearedPotential S G η [(1,0)] (toCell (toCoord S (v-r))) =
    η.profile r * (η.profile ⋆[L, volume] S.lift G) (v-r)
  rw [show v-r-v = -r by abel, η.even, smear_singleton_convolution S hG.1]

/-- The physical pairing for an arbitrary reduced displacement. This form
can be paired directly with a periodization change-of-variables theorem. -/
theorem symmetricSmearPair_eq_physical_pair (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (q : Cell) :
    symmetricSmearPair S G η q =
      ∫ y, (η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile) y *
        G (q-toCell (toCoord S y)) := by
  have onto : Function.Surjective toCell :=
    (IsOpenQuotientMap.piMap fun _ : Fin 3 =>
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)))).surjective
  obtain ⟨a,rfl⟩ := onto q
  let v := fromCoord S a
  have eqn : toCell a = toCell (toCoord S v) := (congrArg toCell (toCoord_fromCoord S a)).symm
  rw [eqn, symmetricSmearPair_eq_double_convolution S hG]
  apply integral_congr_ae
  filter_upwards with y
  change (η.profile ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η.profile) y * G (toCell (toCoord S (v-y))) = _
  rw [reduced_sub]

private theorem translated_pair (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (a b : Cell) :
    (∫ θ, periodizedSmear S η.profile (θ-a) * smearedPotential S G η [(1,0)] (θ-b)
      ∂cellMeasure S) = smearPair S G η (a-b) := by
  let f (θ : Cell) := periodizedSmear S η.profile (θ-a) * smearedPotential S G η [(1,0)] (θ-b)
  have hh : (∫ θ, f (θ+b) ∂cellMeasure S) = ∫ θ, f θ ∂cellMeasure S := by
    simp only [cellMeasure, integral_smul_measure, integral_add_right_eq_self]
  change (∫ θ, f θ ∂cellMeasure S) = _
  rw [← hh]
  apply integral_congr_ae
  filter_upwards with θ
  simp only [f, add_sub_cancel_right, show θ+b-a = θ-(a-b) by abel]

/-- Integrate a smeared finite source against another one, including coincident sources. -/
theorem smear_pairing_list (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X Y : List (ℝ × Cell)) :
    (∫ θ, smearedCharge S η X θ * smearedPotential S G η Y θ ∂cellMeasure S) =
      (X.map fun a => (Y.map fun b => a.1*b.1*smearPair S G η (a.2-b.2)).sum).sum := by
  let p := periodizedSmear S η.profile
  let k := smearedPotential S G η [(1,0)]
  have hp : Continuous p := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have hk : Continuous k := continuous_of_isSmoothCell (smearedPotential_contDiff S hG η _)
  have hs (a : ℝ × Cell) (Z : List (ℝ × Cell)) :
      (∫ θ, (a.1*p (θ-a.2)) * smearedPotential S G η Z θ ∂cellMeasure S) =
        (Z.map fun b => a.1*b.1*smearPair S G η (a.2-b.2)).sum := by
    induction Z with
    | nil =>
      simp only [smearedPotential_sources S hG η [], List.map_nil, List.sum_nil, mul_zero, integral_zero]
    | cons b Z ih =>
      have point (θ : Cell) : smearedPotential S G η (b::Z) θ =
          b.1*k (θ-b.2) + smearedPotential S G η Z θ := by
        rw [smearedPotential_sources S hG η (b::Z), smearedPotential_sources S hG η Z]
        rfl
      have hi := (((hp.comp (continuous_id.sub (continuous_const (y := a.2)))).const_mul a.1).mul
        ((hk.comp (continuous_id.sub (continuous_const (y := b.2)))).const_mul b.1)).integrable_of_hasCompactSupport
        (μ := cellMeasure S) (.of_compactSpace _)
      have hj := (((hp.comp (continuous_id.sub (continuous_const (y := a.2)))).const_mul a.1).mul
        (continuous_of_isSmoothCell (smearedPotential_contDiff S hG η Z))).integrable_of_hasCompactSupport
        (μ := cellMeasure S) (.of_compactSpace _)
      simp only [point, mul_add, List.map_cons, List.sum_cons]
      refine (integral_add hi hj).trans ?_
      refine congrArg₂ (· + ·) ?_ ih
      rw [← translated_pair S G η a.2 b.2, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with θ
      change (a.1*p (θ-a.2))*(b.1*k (θ-b.2)) = a.1*b.1*(p (θ-a.2)*k (θ-b.2))
      ring
  induction X with
  | nil => simp [smearedCharge]
  | cons a X ih =>
    have point (θ : Cell) : smearedCharge S η (a::X) θ =
        a.1*p (θ-a.2) + smearedCharge S η X θ := rfl
    have hc := continuous_of_isSmoothCell (smearedPotential_contDiff S hG η Y)
    have hi := (((hp.comp (continuous_id.sub (continuous_const (y := a.2)))).const_mul a.1).mul hc).integrable_of_hasCompactSupport
      (μ := cellMeasure S) (.of_compactSpace _)
    have hj := ((continuous_of_isSmoothCell (smearedCharge_smooth S η X)).mul hc).integrable_of_hasCompactSupport
      (μ := cellMeasure S) (.of_compactSpace _)
    simp only [point, add_mul, List.map_cons, List.sum_cons]
    exact (integral_add hi hj).trans (congrArg₂ (· + ·) (hs a Y) ih)


private theorem ordered_pair_sum {N : ℕ} (r : Fin N → Cell) (k : Cell → ℝ) :
    (∑ i, ∑ j, k (r i - r j)) =
      N*k 0 + ∑ i, ∑ j ∈ Finset.Iio i, (k (r i-r j)+k (r j-r i)) := by
  classical
  let F (i j : Fin N) := k (r i-r j)
  have tri (f : Fin N → Fin N → ℝ) (i : Fin N) :
      (∑ j ∈ Finset.Iio i, f i j) = ∑ j, if j < i then f i j else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp
  have pt (i j : Fin N) : F i j = (if j = i then k 0 else 0) +
      (if j < i then F i j else 0) + (if i < j then F i j else 0) := by
    rcases lt_trichotomy j i with h|h|h
    · simp [h, h.ne, h.not_gt]
    · subst j; simp [F]
    · simp [h, h.ne', h.not_gt]
  have sw : (∑ i, ∑ j, if i < j then F i j else 0) =
      ∑ i, ∑ j, if j < i then F j i else 0 := Finset.sum_comm
  change (∑ i, ∑ j, F i j) = _
  conv_lhs => enter [2,i,2,j]; rw [pt]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sw]
  simp_rw [tri (fun i j => k (r i-r j)), tri (fun i j => k (r j-r i))]
  dsimp [F]
  ring

/-- The primitive contribution to the full field, including the clamped diagonal. -/
def primitiveClampedEnergy {Λ : Lattice} (M : NeutralMotif Λ) (G₁ : Cell → ℝ)
    (η : NeutralSmear) : ℝ :=
  (∫ θ, smearedCharge Λ η (motifCharges M) θ * smearedPotential Λ G₁ η (motifCharges M) θ
    ∂cellMeasure Λ)/2

/-- The full physical field has the clamped energy, one half self value per
electron, and the same electronic pair sum as the bare Hamiltonian. -/
theorem GibbsCell.dirichlet_eq_coulomb_self {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    {G₁ : Cell → ℝ} (h₁ : IsPeriodicGreen Λ G₁) (x : SectorConfig (M.q*l^3)) :
    let S := Λ.supercell l hl
    let k := symmetricSmearPair S B.green η
    B.dirichletEnergy η x = (l:ℝ)^3 * primitiveClampedEnergy M G₁ η +
      (M.q*l^3 : ℕ) * k 0 / 2 + coulomb M l hl k x := by
  classical
  let _ := M.fintypeSite
  intro S k
  let n := clampedCharges M l hl
  let e := List.ofFn (fun i : Fin (M.q*l^3) => ((-1:ℝ),(x i).1))
  let P (X Y : List (ℝ × Cell)) := fun θ => smearedCharge S η X θ * smearedPotential S B.green η Y θ
  have hi (X Y) : Integrable (P X Y) (cellMeasure S) :=
    ((continuous_of_isSmoothCell (smearedCharge_smooth S η X)).mul
      (continuous_of_isSmoothCell (smearedPotential_contDiff S B.green_eq η Y))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have he : electronicPairing S B.green η n e =
      (∫ θ, P e n θ ∂cellMeasure S) + (∫ θ, P n e θ ∂cellMeasure S) +
        (∫ θ, P e e θ ∂cellMeasure S) := by
    exact (integral_add ((hi e n).add (hi n e)) (hi e e)).trans
      (congrArg (· + ∫ θ, P e e θ ∂cellMeasure S) (integral_add (hi e n) (hi n e)))
  let K := smearPair S B.green η
  let R (j : (Fin 3 → Fin l) × M.Site) :=
    toCell (toCoord S (M.nuclearPosition l j.1 j.2))
  let U (i : Fin (M.q*l^3)) (j : (Fin 3 → Fin l) × M.Site) :=
    M.charge j.2 * K ((x i).1-R j)
  let V (i : Fin (M.q*l^3)) (j : (Fin 3 → Fin l) × M.Site) :=
    M.charge j.2 * K (R j-(x i).1)
  have hpair (X Y) := smear_pairing_list S B.green_eq η X Y
  change electronicPairing _ _ _ _ _ = _ at he
  simp only [P, hpair] at he
  simp only [e,n,clampedCharges,List.map_ofFn,List.map_map,Function.comp_apply, List.sum_ofFn,
    Finset.sum_map_toList, mul_neg_one,neg_neg,one_mul,neg_mul,Finset.sum_neg_distrib] at he
  change electronicPairing S B.green η n e =
    -(∑ i, ∑ j, U i j) + -(∑ j, ∑ i, V i j) +
    ∑ i, ∑ j, K ((x i).1-(x j).1) at he
  rw [Finset.sum_comm (f := fun j i => V i j), ordered_pair_sum] at he
  have ek (d : Cell) : 2*k d = K d + K (-d) := by dsimp [k, symmetricSmearPair,K]; ring
  have ek0 : k 0 = K 0 := by simp [k,K,symmetricSmearPair]
  have en : 2*(∑ i : Fin (M.q*l^3), ∑ j : (Fin 3 → Fin l) × M.Site, M.charge j.2*k ((x i).1-R j)) =
      (∑ i, ∑ j, U i j) + ∑ i, ∑ j, V i j := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [U,V]; have h := ek ((x i).1-R j); rw [neg_sub] at h
    linear_combination M.charge j.2 * h
  have ee : 2*(∑ i : Fin (M.q*l^3), ∑ j ∈ Finset.Iio i, k ((x i).1-(x j).1)) =
      ∑ i, ∑ j ∈ Finset.Iio i, (K ((x i).1-(x j).1) + K ((x j).1-(x i).1)) := by
    simp only [Finset.mul_sum, ek, neg_sub]
  have hf := B.field_energy_split η h₁ x
  change B.dirichletEnergy η x = _
  unfold GibbsCell.dirichletEnergy
  rw [hf]
  change 4*Real.pi*((l:ℝ)^3 * _ + electronicPairing S B.green η n e) / (8*Real.pi) = _
  rw [he,ek0]
  unfold coulomb
  simp only [Fintype.sum_prod_type] at en
  have cancel (z : ℝ) : 4 * Real.pi * z / (8 * Real.pi) = z / 2 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [cancel]
  unfold primitiveClampedEnergy
  simp only [Fintype.sum_prod_type]
  dsimp only [R] at en
  linarith only [ee, en]


/-- The replicated clamped attraction for a prescribed short kernel. -/
def shortAttraction {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (w : Cell → ℝ) (x : SectorConfig (M.q*l^3)) : ℝ := by
  classical
  let _ := M.fintypeSite
  exact ∑ i, ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
    M.charge a * w ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a)))

/-- Transfer the short-kernel identity from Haar-a.e. displacements to the
actual configuration measure. The electronic background has a favorable sign. -/
theorem coulomb_short_lower_ae {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (G K w : Cell → ℝ) (m : ℝ) (hm : 0 ≤ m) (hw : ∀ θ, 0 ≤ w θ)
    (hs : G =ᵐ[μcell] fun θ => K θ + w θ - m) :
    ∀ᵐ x ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3),
      coulomb M l hl K x - shortAttraction M hl w x ≤ coulomb M l hl G x := by
  classical
  let _ := M.fintypeSite
  have hh : G =ᵐ[μcell] ((K+w) + fun _ => -m) :=
    hs.mono fun θ hx => by simpa only [Pi.add_apply, sub_eq_add_neg] using hx
  filter_upwards [coulomb_congr_ae M l hl hh] with x hx
  rw [hx, coulomb_add, coulomb_add, coulomb_constant]
  have hp : 0 ≤ ∑ i : Fin (M.q*l^3), ∑ j ∈ Finset.Iio i, w ((x i).1-(x j).1) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw _
  have hA : coulomb M l hl w x =
      (∑ i : Fin (M.q*l^3), ∑ j ∈ Finset.Iio i, w ((x i).1-(x j).1)) - shortAttraction M hl w x := rfl
  rw [hA, neg_neg]
  linarith only [hp, show 0 ≤ m*((M.q*l^3 : ℕ):ℝ)*(((M.q*l^3 : ℕ):ℝ)+1)/2 by positivity]

private lemma level_density_one {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) (j : ℕ) :
    (∫ x, ‖B.ψ j x‖^2 ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 := by
  let u := B.ψ j
  have hi := (integral_re (L2.integrable_inner (𝕜 := ℂ) u u))
  calc
    _ = ∫ x, (inner ℂ (u x) (u x)).re ∂fermionConfigMeasure (Λ.supercell l hl) _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (u x)).symm
    _ = (inner ℂ u u).re := hi
    _ = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    _ = 1 := by rw [show ‖u‖ = 1 from B.ortho.norm_eq_one j]; norm_num

/-- The canonical lower-bound transfer. The sole analytic estimates concern
the short kernel at pair displacements, its one-body nuclear form, and the
single smeared self value. The clamped contribution is the actual primitive
Poisson pairing. The arbitrary common shift cancels on each eigenstate. -/
theorem GibbsCell.level_stability_of_short {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    {G₁ : Cell → ℝ} (h₁ : IsPeriodicGreen Λ G₁) (w : Cell → ℝ)
    (m b D c : ℝ) (hm : 0 ≤ m) (j : ℕ) :
    let S := Λ.supercell l hl
    let μ := fermionConfigMeasure S (M.q*l^3)
    let K := symmetricSmearPair S B.green η
    let ρ := fun x => ‖B.ψ j x‖^2
    K 0 ≤ b →
    (∀ θ, 0 ≤ w θ) →
    (B.green =ᵐ[μcell] fun θ => K θ+w θ-m) →
    Integrable (fun x => shortAttraction M hl w x * ρ x) μ →
    (∫ x, shortAttraction M hl w x * ρ x ∂μ) ≤ B.levelKineticEnergy j / 2 + D*(M.q*l^3 : ℕ) →
    c + (1/2:ℝ)*B.levelKineticEnergy j + B.levelDirichletEnergy η j -
      (primitiveClampedEnergy M G₁ η + M.q*(b/2+D))*(l:ℝ)^3 ≤ B.levels.energy j+c := by
  intro S μ K ρ hb hw hsplit hA hHardy
  let N := M.q*l^3
  let C := (l:ℝ)^3*primitiveClampedEnergy M G₁ η + (N:ℝ)*K 0/2
  have hρ : Integrable ρ μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (B.ψ j))).1 (Lp.memLp _)
  have hD : Continuous (B.dirichletEnergy η) := by
    apply Continuous.div_const
    let f (x : SectorConfig (M.q*l^3)) (θ : Cell) := ‖neutralField S B.green η (chargeList M hl x) θ‖^2
    have hc : Continuous f.uncurry := ((B.continuous_configurationField η).comp
      (continuous_snd.prodMk continuous_fst)).norm.pow 2
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := cellMeasure S) hc isCompact_univ)
  have hi : Integrable (fun x => B.dirichletEnergy η x * ρ x) μ :=
    hρ.bdd_mul hD.aestronglyMeasurable (ae_of_all _ fun x =>
      (ContinuousMap.mk _ hD).norm_coe_le_norm x)
  have hfield : B.levelDirichletEnergy η j = ∫ x, B.dirichletEnergy η x * ρ x ∂μ := by
    unfold GibbsCell.levelDirichletEnergy
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (by exact ((Lp.aestronglyMeasurable (B.ψ j)).norm.pow 2).aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp [ρ, smul_eq_mul, mul_comm,μ,S]
  obtain ⟨hV, hE⟩ := B.level_coulomb_energy j
  have hp : ∀ᵐ x ∂μ, B.dirichletEnergy η x * ρ x ≤
      (coulomb M l hl B.green x * ρ x + shortAttraction M hl w x * ρ x) + C*ρ x := by
    filter_upwards [coulomb_short_lower_ae M hl B.green K w m hm hw hsplit] with x h
    have eqn := B.dirichlet_eq_coulomb_self η h₁ x
    change B.dirichletEnergy η x = C + coulomb M l hl K x at eqn
    rw [eqn]
    have huv := mul_le_mul_of_nonneg_right h (show 0 ≤ ρ x from sq_nonneg _)
    linarith only [show (coulomb M l hl K x-shortAttraction M hl w x)*ρ x ≤ _ from huv,
      add_mul C (coulomb M l hl K x) (ρ x), sub_mul (coulomb M l hl K x) (shortAttraction M hl w x) (ρ x)]
  have h := integral_mono_ae hi ((hV.add hA).add (hρ.const_mul C)) hp
  have htotal := (integral_add (hV.add hA) (hρ.const_mul C)).trans
    (congrArg₂ (· + ·) (integral_add hV hA) (integral_const_mul C ρ))
  have h' := h.trans_eq htotal
  rw [show (∫ x, ρ x ∂μ) = 1 from level_density_one B j, mul_one, ← hfield, hE] at h'
  change _ ≤ (B.levels.energy j - B.levelKineticEnergy j + _) + C at h'
  have self := mul_le_mul_of_nonneg_left hb (show 0 ≤ (N:ℝ) by positivity)
  dsimp [C,N] at h' self
  push_cast at h' self hHardy
  nlinarith only [h',self,hHardy]

/-- The short-range nuclear potential seen by one tag, with all translated
clamped sites and their physical charges. -/
def shortNuclearPotential {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (w : Cell → ℝ) (θ : Cell) : ℝ := by
  classical
  let _ := M.fintypeSite
  exact ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
    M.charge a * w (θ - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j a)))

/-- A one-tag cutoff bound uses one quarter of the squared physical
gradients of that tag. Summing tags and extending in H¹ retains one half
of the total kinetic energy. The mass loss is D per electron. -/
theorem GibbsCell.level_stability_of_tag_cutoffs {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear)
    {G₁ : Cell → ℝ} (h₁ : IsPeriodicGreen Λ G₁) (w : Cell → ℝ)
    (m b D c : ℝ) (hm : 0 ≤ m) (j : ℕ) :
    let S := Λ.supercell l hl
    let N := M.q*l^3
    let μ := fermionConfigMeasure S N
    let K := symmetricSmearPair S B.green η
    let W := shortNuclearPotential M hl w
    K 0 ≤ b →
    (∀ θ, 0 ≤ w θ) →
    (B.green =ᵐ[μcell] fun θ => K θ+w θ-m) →
    (∀ k (i : Fin N), let v := sectorTruncate S k (B.ψ j)
      let g := fun x : SectorConfig N => W (x i).1 * ‖v x‖^2
      Integrable g μ ∧ (∫ x, g x ∂μ) ≤
        (∑ d, ‖sectorGradient S v i d‖^2)/4 + D*‖v‖^2) →
    c + (1/2:ℝ)*B.levelKineticEnergy j + B.levelDirichletEnergy η j -
      (primitiveClampedEnergy M G₁ η + M.q*(b/2+D))*(l:ℝ)^3 ≤ B.levels.energy j+c := by
  classical
  intro S N μ K W hb hw hs htag
  have hpos (x) : 0 ≤ shortAttraction M hl w x := by
    let _ := M.fintypeSite
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg
      fun a _ => mul_nonneg (M.charge_pos a).le (hw _)
  have h := sector_nonneg_form_of_cutoffs S (B.ψ j) (B.graph j).memH1
    (shortAttraction M hl w) hpos (1/2) (D*(N:ℝ)) (by
      intro k v
      let g (i : Fin N) (x : SectorConfig N) := W (x i).1 * ‖v x‖^2
      have eqn (x) : shortAttraction M hl w x * ‖v x‖^2 = ∑ i, g i x := Finset.sum_mul ..
      have hi (i) : Integrable (g i) μ := (htag k i).1
      simp only [eqn]
      refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
      rw [integral_finsetSum _ (fun i _ => hi i)]
      have hgrad : (sectorKin S v v).re = (∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/2 := by
        have e : sectorKin S v v = (((∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/2 : ℝ) : ℂ) := by
          rw [sectorKin_eq_gradPairing S v v (sectorTruncate_smooth S k _) (sectorTruncate_smooth S k _)]
          simp only [inner_self_eq_norm_sq_to_K]
          change (1/2 : ℂ)*(∑ i, ∑ d, ((‖sectorGradient S v i d‖ : ℂ)^2)) = _
          push_cast
          ring
        exact congrArg Complex.re e
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (htag k i).2)
      simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      change (∑ i, ∫ x, g i x ∂μ) ≤ (∑ i, ∑ d, ‖sectorGradient S v i d‖^2)/4 + (N:ℝ)*(D*‖v‖^2) at hsum
      linarith only [hsum,hgrad])
  apply B.level_stability_of_short η h₁ w m b D c hm j hb hw hs h.1
  have hn := B.ortho.norm_eq_one j
  simpa only [hn, one_pow, mul_one, GibbsCell.levelKineticEnergy, div_eq_inv_mul] using h.2

end ThermalCrystals.PhysicalBoundary
