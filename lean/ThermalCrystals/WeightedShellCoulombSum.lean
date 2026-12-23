module

public import ThermalCrystals.WeightedShellRelocation
public import ThermalCrystals.GibbsFieldProfile

/-!
# The Coulomb term for the orbitals that replace an electron

The squared change of the Coulomb energy when an electron in a small cube is replaced by one in an
orbital of the cube is bounded by three terms: one for the smeared Coulomb energy, and one for the
short-range part at each of the two positions. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-- The average over the orbitals, summed over the cubes with weights. -/
private def weightedOrbitalMean {n : ℕ} (L : Finset FourierMode) (weight : FourierMode → ℝ≥0∞)
    (f : FourierMode → Fin n → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ c ∈ L, weight c*((n:ℝ≥0∞)⁻¹ * ∑ k, f c k)

private theorem weightedOrbitalMean_mono {n : ℕ} (L : Finset FourierMode) (weight : FourierMode → ℝ≥0∞)
    {f g : FourierMode → Fin n → ℝ≥0∞} (le : ∀ c ∈ L, ∀ k, f c k ≤ g c k) :
    weightedOrbitalMean L weight f ≤ weightedOrbitalMean L weight g :=
  Finset.sum_le_sum fun c hc => mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (Finset.sum_le_sum fun k _ => le c hc k))

private theorem weightedOrbitalMean_add {n : ℕ} (L : Finset FourierMode) (weight : FourierMode → ℝ≥0∞)
    (f g : FourierMode → Fin n → ℝ≥0∞) :
    weightedOrbitalMean L weight (fun c k => f c k+g c k) = weightedOrbitalMean L weight f + weightedOrbitalMean L weight g := by
  simp only [weightedOrbitalMean,Finset.sum_add_distrib,mul_add]

private theorem weightedOrbitalMean_scale {n : ℕ} (L : Finset FourierMode) (weight z : FourierMode → ℝ≥0∞)
    (a : ℝ≥0∞) (f : FourierMode → Fin n → ℝ≥0∞) :
    weightedOrbitalMean L weight (fun c k => a*z c*f c k) = a*weightedOrbitalMean L (fun c => weight c*z c) f := by
  unfold weightedOrbitalMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.mul_sum]
  ring

private theorem weightedOrbitalMean_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (hn : 0 < n) (L : Finset FourierMode) (f : FourierMode → Fin n → α → ℝ≥0∞) :
    weightedOrbitalMean L (fun _ => 1) (fun c k => ∫⁻ x, f c k x ∂μ) ≤
      ∫⁻ x, weightedOrbitalMean L (fun _ => 1) (fun c k => f c k x) ∂μ := by
  have ne : (n:ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hn.ne')
  simp only [weightedOrbitalMean,one_mul]
  refine le_trans ?_ (finset_sum_lintegral_le L (fun c x => (n:ℝ≥0∞)⁻¹*∑ k, f c k x))
  refine Finset.sum_le_sum fun c _ => ?_
  rw [lintegral_const_mul' _ _ ne]
  exact mul_le_mul' le_rfl (finset_sum_lintegral_le Finset.univ (f c))

private theorem shortPole_measurable_joint {Λ : Lattice} (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) :
    Measurable (fun p : SectorConfig (M.q*l^3) × Cell => shortPole M l hl
      (positiveShort (Λ.supercell l hl) η) p.1 p.2) := by
  classical
  let _ := M.fintypeSite
  have hw := positiveShort_measurable (Λ.supercell l hl) η hη
  unfold shortPole
  fun_prop

/-- The squared norm of the Coulomb term for one cube and one orbital, weighted by the electron
count. -/
def cubeCoulombMass {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j t : ℕ)
    (c : FourierMode) (k : Fin (8*2^j)) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let U := countWindow S y (a/2)
  let χ := (countProfile_cartesian S y ha).val
  let h := weightedShellSpacing h₀ (weightedShellCap j) m
  let θ := shellCubeCutoff S (toCell (toCoord S y)) h c
  let u := countShell S N χ j (B.fermionKet t)
  ∫⁻ q, ENNReal.ofReal (max 1 (electronCount U q)) * ∫⁻ r,
    ‖relocKernel S (particles_pos M hl) (coulomb M l hl B.green) ((Q.cube j c s).g k) θ u (q,r)‖ₑ^2
      ∂spaceSpinMeasure S ∂fermionConfigMeasure S N

/-- The average of these squared norms over the orbitals, summed over the cubes of one shell with
the weight `K^m`. -/
def shellCoulombMass {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j t : ℕ) : ℝ≥0∞ :=
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  ENNReal.ofReal (K^m)*∑ c ∈ labels R h, (((8*2^j:ℕ):ℝ≥0∞))⁻¹ * ∑ k, cubeCoulombMass B ha Q s j t c k

private theorem anchor_pole_split {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {β : ℝ} (B : GibbsCell M β l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (s : Fin 2) :
    let S := Λ.supercell l hl
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let V := coulomb M l hl B.green
    let P := shortPole M l hl (positiveShort S η)
    ∀ᵐ x ∂fermionConfigMeasure S (M.q*l^3), ∀ g : Lp ℂ 2 (spaceSpinMeasure S),
      (∫⁻ r, ENNReal.ofReal (‖g r‖^2) * ENNReal.ofReal ((V (Function.update x i r)-V x)^2) ∂spaceSpinMeasure S) ≤
        3*(smearedTagMean B η s g i x +
           (∫⁻ r, ENNReal.ofReal (‖g r‖^2)*ENNReal.ofReal (P x r.1^2) ∂spaceSpinMeasure S) +
           ∫⁻ r, ENNReal.ofReal (‖g r‖^2)*ENNReal.ofReal (P x (x i).1^2) ∂spaceSpinMeasure S) := by
  intro S i V P
  filter_upwards [shell_coulomb_pole_split B η hη s] with x bd
  intro g
  let dens (r : Cell × Fin 2) := ENNReal.ofReal (‖g r‖^2)
  let L (r : Cell × Fin 2) := ENNReal.ofReal ((smearedCoulomb η l hl B (Function.update x i (r.1,s))-
      smearedCoulomb η l hl B x)^2)
  let U (r : Cell × Fin 2) := ENNReal.ofReal (P x r.1^2)
  let T := ENNReal.ofReal (P x (x i).1^2)
  have md : Measurable dens := ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2).ennreal_ofReal
  have cm : Continuous (smearedCoulomb η l hl B) := by
    unfold smearedCoulomb coulomb
    have ck := symmetricSmearPair_continuous _ B.green_eq η
    fun_prop
  have mL : Measurable L := by
    have upd : Continuous (fun r : Cell × Fin 2 => Function.update x i (r.1,s)) := by fun_prop
    exact (((cm.comp upd).sub continuous_const).pow 2).measurable.ennreal_ofReal
  have mU : Measurable U :=
    (((shortPole_measurable_joint M hl η hη).comp (measurable_const.prodMk measurable_fst)).pow_const 2).ennreal_ofReal
  change _ ≤ 3*((∫⁻ r, dens r*L r ∂spaceSpinMeasure S) + (∫⁻ r, dens r*U r ∂spaceSpinMeasure S) +
    ∫⁻ r, dens r*T ∂spaceSpinMeasure S)
  have m1 : Measurable (fun r => dens r*L r) := md.mul mL
  have m2 : Measurable (fun r => dens r*L r+dens r*U r) := m1.add (md.mul mU)
  rw [← lintegral_add_left m1,← lintegral_add_left m2,
    ← lintegral_const_mul' _ _ (by norm_num : (3:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono_ae
  filter_upwards [bd] with r hr
  refine (mul_le_mul' le_rfl hr).trans_eq ?_
  change dens r*(3*(L r+U r+T)) = 3*((dens r*L r+dens r*U r)+dens r*T)
  ring

/-- The sum over the cubes of one shell is bounded by the terms for the smeared Coulomb energy and
for the short-range part at the new and the old position. -/
theorem shellCoulombMass_level_split {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : GibbsCell M β l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl)) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j t : ℕ) :
    let S := Λ.supercell l hl
    let χ := (countProfile_cartesian S y ha).val
    let N := M.q*l^3
    let i := (⟨0,particles_pos M hl⟩ : Fin N)
    shellCoulombMass B ha Q s j t ≤ 3*∫⁻ x,
      ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2) * (smearedTagEnergy B η Q s j i x +
        shortAnchorEnergy M hl η Q s j x + shortTagEnergy M hl η Q s j x) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N := by
  intro S χ N i
  let μ := fermionConfigMeasure S N
  let ν := spaceSpinMeasure S
  let K := weightedShellCap j
  let h := weightedShellSpacing h₀ K m
  let L := labels R h
  let n := 8*2^j
  let θ (c : FourierMode) := shellCubeCutoff S (toCell (toCoord S y)) h c
  let g (c : FourierMode) (k : Fin n) := (Q.cube j c s).g k
  let V := coulomb M l hl B.green
  let gate (x : SectorConfig N) := ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2)
  let cut (x : SectorConfig N) (c : FourierMode) := ENNReal.ofReal ((θ c (x i).1)^2)
  let mass (x : SectorConfig N) := ‖B.ψ t x‖ₑ^2
  let mean (c : FourierMode) (k : Fin n) (x : SectorConfig N) := ∫⁻ r, ENNReal.ofReal (‖g c k r‖^2) *
    ENNReal.ofReal ((V (Function.update x i r)-V x)^2) ∂ν
  let full (c : FourierMode) (k : Fin n) (x : SectorConfig N) :=
    (gate x*ENNReal.ofReal K*cut x c*mean c k x)*mass x
  have pos : 0 ≤ K := zero_le_one.trans (weightedShellCap_one_le j)
  have cap : ENNReal.ofReal (K^(m+1)) = ENNReal.ofReal (K^m)*ENNReal.ofReal K := by
    rw [pow_succ,ENNReal.ofReal_mul (pow_nonneg pos _)]
  have hs (c k) : cubeCoulombMass B ha Q s j t c k ≤ ∫⁻ x, full c k x ∂μ :=
    shell_reloc_swap_le B V (coulomb_aestronglyMeasurable M l hl B.green_eq.1.aestronglyMeasurable)
      y ha fit (g c k) (θ c) j t
  have raw : shellCoulombMass B ha Q s j t ≤
      ENNReal.ofReal (K^m)*∫⁻ x, weightedOrbitalMean L (fun _ => 1) (fun c k => full c k x) ∂μ := by
    have bd := (weightedOrbitalMean_mono L (fun _ => 1) (fun c _ k => hs c k)).trans
      (weightedOrbitalMean_integral μ (show 0 < n by dsimp [n]; positivity) L full)
    exact (by simpa only [shellCoulombMass,weightedOrbitalMean,one_mul] using mul_le_mul' (le_refl (ENNReal.ofReal (K^m))) bd)
  refine raw.trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (by norm_num : (3:ℝ≥0∞) ≠ ⊤)]
  apply lintegral_mono_ae
  filter_upwards [anchor_pole_split B η hη s] with x split
  let P := shortPole M l hl (positiveShort S η) x
  let long (c : FourierMode) (k : Fin n) := smearedTagMean B η s (g c k) i x
  let newPole (c : FourierMode) (k : Fin n) := ∫⁻ r, ENNReal.ofReal (‖g c k r‖^2)*ENNReal.ofReal (P r.1^2) ∂ν
  let oldPole (c : FourierMode) (k : Fin n) := ∫⁻ r, ENNReal.ofReal (‖g c k r‖^2)*ENNReal.ofReal (P (x i).1^2) ∂ν
  let sum (c : FourierMode) (k : Fin n) := long c k + newPole c k + oldPole c k
  let z := 3*gate x*ENNReal.ofReal K*mass x
  have le (c : FourierMode) (k : Fin n) : full c k x ≤ z*cut x c*sum c k := by
    have b : mean c k x ≤ 3*sum c k := split (g c k)
    dsimp only [full]
    calc _ ≤ (gate x*ENNReal.ofReal K*cut x c*(3*sum c k))*mass x := mul_le_mul' (mul_le_mul' le_rfl b) le_rfl
      _ = _ := by dsimp only [z]; ring
  refine (mul_le_mul' le_rfl (weightedOrbitalMean_mono L (fun _ => 1) (fun c _ k => le c k))).trans_eq ?_
  rw [weightedOrbitalMean_scale]
  simp only [one_mul]
  dsimp only [sum]
  rw [weightedOrbitalMean_add,weightedOrbitalMean_add]
  change ENNReal.ofReal (K^m)*(z*(weightedOrbitalMean L (cut x) long + weightedOrbitalMean L (cut x) newPole +
    weightedOrbitalMean L (cut x) oldPole)) = 3*(gate x * (ENNReal.ofReal (K^(m+1))*weightedOrbitalMean L (cut x) long +
      ENNReal.ofReal (K^(m+1))*weightedOrbitalMean L (cut x) newPole +
      ENNReal.ofReal (K^(m+1))*weightedOrbitalMean L (cut x) oldPole) * mass x)
  rw [cap]
  dsimp only [z]
  ring

private theorem measurable_smearedPole_mean {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) {y : Phys} {R h₀ A : ℝ} {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (j : ℕ)
    (z : SectorConfig (M.q*l^3) × (Cell × Fin 2) → Cell) (mz : Measurable z) :
    let S := Λ.supercell l hl
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let K := weightedShellCap j
    let h := weightedShellSpacing h₀ K m
    Measurable (fun x : SectorConfig (M.q*l^3) => ENNReal.ofReal (K^(m+1)) * ∑ c ∈ labels R h,
      ENNReal.ofReal ((theta S (toCell (toCoord S y)) h c (x i).1)^2) *
      ((((8*2^j:ℕ):ℝ≥0∞))⁻¹ * ∑ k, ∫⁻ r, ENNReal.ofReal (‖(Q.cube j c s).g k r‖^2) *
        ENNReal.ofReal ((shortPole M l hl (positiveShort S η) x (z (x,r)))^2) ∂spaceSpinMeasure S)) := by
  intro S i K h
  have mp := (((shortPole_measurable_joint M hl η hη).comp (measurable_fst.prodMk mz)).pow_const 2).ennreal_ofReal
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro c _
  have mt : Measurable (fun x : SectorConfig (M.q*l^3) => (shellCubeCutoff S (toCell (toCoord S y)) h c) (x i).1) :=
    (shellCubeCutoff ..).continuous.measurable.comp (measurable_fst.comp (measurable_pi_apply i))
  apply ((mt.pow_const 2).ennreal_ofReal).mul
  apply Measurable.const_mul
  apply Finset.measurable_fun_sum
  intro k _
  have md := ((((Lp.stronglyMeasurable ((Q.cube j c s).g k)).measurable.comp
    (measurable_snd (α := SectorConfig (M.q*l^3)))).norm).pow_const 2).ennreal_ofReal
  exact (md.mul mp).lintegral_prod_right'

/-- The sum over finitely many levels of the mixture and over the shells `F` of the integral
of `f`. -/
def StateMixture.shellTrace {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : StateMixture M β l hl) {y : Phys} {a : ℝ} (ha : 0 < a) (F : Finset ℕ) (J : ℕ)
    (f : ℕ → SectorConfig (M.q*l^3) → ℝ≥0∞) : ℝ≥0∞ :=
  let S := Λ.supercell l hl
  let χ := (countProfile_cartesian S y ha).val
  ∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) * ∑ j ∈ F,
    ∫⁻ x, ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2) * f j x * ‖B.ψ t x‖ₑ^2
      ∂fermionConfigMeasure S (M.q*l^3))


/-- The bound by three terms, summed over finitely many levels of the mixture. -/
theorem shellCoulombMass_split {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : StateMixture M β l hl) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    {y : Phys} {a R h₀ A : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius (Λ.supercell l hl)) {m : ℕ}
    (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ) :
    let i := (⟨0,particles_pos M hl⟩ : Fin (M.q*l^3))
    let trace := B.shellTrace (y := y) ha F J
    (∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
      ∑ j ∈ F, shellCoulombMass B.toGibbsCell ha Q s j t)) ≤
      3*(trace (fun j => smearedTagEnergy B.toGibbsCell η Q s j i) +
        trace (shortAnchorEnergy M hl η Q s) + trace (shortTagEnergy M hl η Q s)) := by
  intro i tr
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let χ := (countProfile_cartesian S y ha).val
  let gate (j : ℕ) (x : SectorConfig N) := ENNReal.ofReal (shellCutoff j (∑ k, χ (x k).1)^2)
  let p (t : ℕ) := ENNReal.ofReal (B.weight t)
  let long := fun j => smearedTagEnergy B.toGibbsCell η Q s j i
  let newPole := shortAnchorEnergy M hl η Q s
  let oldPole := shortTagEnergy M hl η Q s
  let obs (f : ℕ → SectorConfig N → ℝ≥0∞) (j t : ℕ) :=
    ∫⁻ x, gate j x*f j x*‖B.ψ t x‖ₑ^2 ∂μ
  have mg (j : ℕ) : Measurable (gate j) := by
    have cnt : Continuous (fun x : SectorConfig N => ∑ k, χ (x k).1) := by fun_prop
    exact (((shellCutoff_smooth j).continuous.comp cnt).pow 2).measurable.ennreal_ofReal
  have part (j t) : shellCoulombMass B.toGibbsCell ha Q s j t ≤ 3*(obs long j t+obs newPole j t+obs oldPole j t) := by
    refine (shellCoulombMass_level_split B.toGibbsCell η hη ha fit Q s j t).trans_eq (congrArg (3*·) ?_)
    have mψ := (Lp.stronglyMeasurable (B.ψ t)).measurable.eNorm.pow_const 2
    have m1 : Measurable (fun x => gate j x*long j x*‖B.ψ t x‖ₑ^2) :=
      ((mg j).mul (smearedTagEnergy_measurable B.toGibbsCell η Q s j i)).mul mψ
    have m2 : Measurable (fun x => gate j x*newPole j x*‖B.ψ t x‖ₑ^2) :=
      ((mg j).mul (measurable_smearedPole_mean η hη Q s j (fun p => p.2.1) (measurable_fst.comp measurable_snd))).mul mψ
    dsimp only [obs]
    rw [← lintegral_add_left m1]
    have m12 : Measurable (fun x => gate j x*long j x*‖B.ψ t x‖ₑ^2+gate j x*newPole j x*‖B.ψ t x‖ₑ^2) := m1.add m2
    rw [← lintegral_add_left m12]
    exact lintegral_congr fun x => by dsimp only [gate,long,newPole,oldPole,χ,S]; ring
  change (∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, shellCoulombMass B.toGibbsCell ha Q s j t)) ≤ _
  refine (Finset.sum_le_sum (fun t (_ : t ∈ Finset.range J) => mul_le_mul' (le_refl (p t))
    (mul_le_mul' (le_refl (N:ℝ≥0∞)) (Finset.sum_le_sum (fun j (_ : j ∈ F) => part j t))))).trans_eq ?_
  change (∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, 3*(obs long j t+obs newPole j t+obs oldPole j t))) =
    3*((∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, obs long j t)) +
      (∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, obs newPole j t)) +
      ∑ t ∈ Finset.range J, p t*((N:ℝ≥0∞)*∑ j ∈ F, obs oldPole j t))
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
  simp only [mul_add,Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  ac_rfl

/-- The moment of the electron count increases with the set and with the exponent. -/
theorem shell_moment_mono {S : Lattice} {N : ℕ} {U W : Set Cell} (sub : U ⊆ W) (wm : MeasurableSet W)
    {d k : ℕ} (dk : d ≤ k) (u : SpaceSpinL2 S N) :
    WeightedDerivatives.moment S U d u ≤ WeightedDerivatives.moment S W k u := by
  refine (moment_mono sub wm d u).trans ?_
  unfold WeightedDerivatives.moment
  refine integral_mono (WeightedDerivatives.moment_integrable _ wm d u) (WeightedDerivatives.moment_integrable _ wm k u) (fun q => ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [electronCount_nonneg W q]) dk) (sq_nonneg _)

/-- The weighted kinetic energy increases with the cutoff and with the exponent. -/
theorem shell_kinetic_mono {S : Lattice} {N : ℕ} (u : SpaceSpinL2 S N) {χ ζ : C(Cell,ℝ)}
    (hn : ∀ x, 0 ≤ χ x) (sub : ∀ x, χ x ≤ ζ x) {d k : ℕ} (dk : d ≤ k) :
    WeightedDerivatives.weightedKinetic S χ χ d u ≤ WeightedDerivatives.weightedKinetic S ζ ζ k u := by
  refine (weightedKinetic_mono u hn hn sub sub d).trans ?_
  unfold WeightedDerivatives.weightedKinetic
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [pair_self,pair_self]
  refine integral_mono (weight_integrable ζ ζ d i _) (weight_integrable ζ ζ k i _) (fun q => ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [weight_eq,weight_eq]
  have zn (x) := (hn x).trans (sub x)
  have cnt := Finset.sum_nonneg (s := Finset.univ) (fun (v : Fin N) _ => zn (q v).1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (zn _)

/-- The mean field energy in a ball is finite and increases with the radius. -/
theorem field_collar_enlarge {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {β : ℝ}
    (B : StateMixture M β l hl) (η : NeutralSmear) (y : Phys) {a b : ℝ} (ab : a ≤ b) :
    let S := Λ.supercell l hl
    let E := fun r : ℝ => ∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 r)
      (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw
    E a ≤ E b ∧ E b ≠ ⊤ := by
  intro S E
  have law (r) : E r = ENNReal.ofReal (∫ v in Metric.closedBall (0:Phys) r,
      B.expectedFieldSquare η (toCell (toCoord S y+toCoord S v))) :=
    B.collar_expectedFieldSquare η (toCoord S y) (isCompact_closedBall _ r)
  rw [law a,law b]
  refine ⟨ENNReal.ofReal_le_ofReal ?_,ENNReal.ofReal_ne_top⟩
  have hq : Continuous (fun v : Phys => toCell (toCoord S y + toCoord S v)) := by
    have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
    exact (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  exact setIntegral_mono_set (((B.continuous_expectedFieldSquare η).comp hq).continuousOn.integrableOn_compact
    (isCompact_closedBall _ b)) (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun _ hx => Metric.closedBall_subset_closedBall ab hx)

/-- The Coulomb term, summed over the cubes and shells and over finitely many levels of the mixture,
is bounded by the weighted kinetic energy, a moment of the electron count and the mean field energy
in a larger ball. -/
theorem weighted_coulomb_sum (Λ : Lattice) (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ R h₀ A a : ℝ} (hη : GreenSmear ρ η.profile)
    (hρa : 2*ρ ≤ a) (ha : 0 < a) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hh₀ : 0 < h₀) (cover : 3*(R+5*h₀) ≤ a) (m : ℕ) :
    ∃ b₀ H C : ℝ, 0 < b₀ ∧ 0 ≤ H ∧ 0 ≤ C ∧ ∀ (b : ℝ) (hb : 0 < b), b₀ ≤ b → ∀ᶠ l in atTop,
      ∀ (hl : 1 ≤ l) (β : ℝ) (B : StateMixture M β l hl) (y : Phys)
        (Q : WeightedShellBanks (Λ.supercell l hl) y R h₀ A m) (s : Fin 2) (F : Finset ℕ) (J : ℕ),
      let S := Λ.supercell l hl
      let k := weightedShellDegree m
      let ζ := (countProfile_cartesian S y hb).val
      (∑ t ∈ Finset.range J, ENNReal.ofReal (B.weight t) * (((M.q*l^3:ℕ):ℝ≥0∞) *
        ∑ j ∈ F, shellCoulombMass B.toGibbsCell ha Q s j t)) ≤ ENNReal.ofReal (H + C *
          ((∑ t ∈ Finset.range J, B.weight t *
            (WeightedDerivatives.weightedKinetic S ζ ζ k (B.ψ t) +
             WeightedDerivatives.moment S (countWindow S y b) (2*(k+2)+1) (B.ψ t))) +
           (∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 b) (fullSmearChart B.toGibbsCell η x (toCoord S y)))
             ∂B.configurationLaw).toReal)) := by
  obtain ⟨L,hL,tagBound⟩ := weighted_smeared_tag_sum Λ η
  obtain ⟨r,hr,long⟩ := tagBound hR hh₀
  obtain ⟨D,hD,anchor⟩ := weighted_short_anchor Λ M η hη hρa ha hA hh₀ cover m
  have ha4 : 0 < 4*a := by positivity
  obtain ⟨U,V,hU,hV,tag⟩ := weighted_short_tag Λ M η (A := A) hη (by linarith : 2*ρ ≤ 4*a)
    ha4 ha (by linarith) hh₀ (by linarith : 3*(R+5*h₀) ≤ (4*a)/4) m
  let q := 125*L*h₀^4
  let z := 125*128*h₀^2*smearMass η.profile
  let C := 15*z+3*(D+U+V)
  have mass0 : 0 ≤ smearMass η.profile := integral_nonneg fun _ => sq_nonneg _
  have q0 : 0 ≤ q := by dsimp [q]; positivity
  have z0 : 0 ≤ z := by dsimp [z]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  let b₀ := max (16*a) r
  have b₀p : 0 < b₀ := hr.trans_le (le_max_right ..)
  refine ⟨b₀,15*q,C,b₀p,by positivity,C0,?_⟩
  intro b hb bb
  have ab : 16*a ≤ b := (le_max_left ..).trans bb
  have rb : r ≤ b := (le_max_right ..).trans bb
  filter_upwards [anchor,tag,eventually_fit Λ (ρ := 2 * b)] with l anc old fits
  intro hl β B y Q s F J S k ζ
  let N := M.q*l^3
  let i := (⟨0,particles_pos M hl⟩ : Fin N)
  let tr := B.shellTrace (y := y) ha F J
  let p := B.weight
  let ξ := (countProfile_cartesian S y (mul_pos two_pos ha4)).val
  let E (r' : ℝ) := ∫⁻ x, ENNReal.ofReal (fieldEnergy (Metric.closedBall 0 r')
    (fullSmearChart B.toGibbsCell η x (toCoord S y))) ∂B.configurationLaw
  let g (t : ℕ) := WeightedDerivatives.weightedKinetic S ζ ζ k (B.ψ t) +
    WeightedDerivatives.moment S (countWindow S y b) (2*(k+2)+1) (B.ψ t)
  let G := ∑ t ∈ Finset.range J, p t*g t
  have fit : 2*b < greenInjectivityRadius S := fits hl
  have fitA : 2*a < greenInjectivityRadius S := by linarith
  have ζ0 (x) : 0 ≤ ζ x := profile_nonneg S y hb fit _
  have ξ0 (x) : 0 ≤ ξ x := profile_nonneg S y (mul_pos two_pos ha4) (by linarith) _
  have deg : 4*m+9 ≤ k := le_max_left _ _
  have mom (t) {d : ℕ} (dk : d ≤ 2*(k+2)+1) {v : ℝ} (vb : v ≤ b) :
      WeightedDerivatives.moment S (countWindow S y v) d (B.ψ t) ≤ g t :=
    (shell_moment_mono (countWindow_mono S y vb) (measurableSet_radialCoreBall _ _ _) dk _).trans
      (le_add_of_nonneg_left (weightedKinetic_nonneg _ _ _ ζ0 ζ0 _))
  have kin (t) : WeightedDerivatives.weightedKinetic S ξ ξ (m+1) (B.ψ t) ≤ g t :=
    (shell_kinetic_mono (B.ψ t) ξ0 (profile_le_larger S y (mul_pos two_pos ha4) hb (by linarith) fit)
      (show m+1 ≤ k by omega)).trans (le_add_of_nonneg_right (moment_nonneg _ _ _))
  have g0 (t) : 0 ≤ g t := add_nonneg (weightedKinetic_nonneg _ _ _ ζ0 ζ0 _) (moment_nonneg _ _ _)
  have G0 : 0 ≤ G := Finset.sum_nonneg fun t _ => mul_nonneg (B.weight_nonneg _) (g0 t)
  have ns : tr (shortAnchorEnergy M hl η Q s) ≤ ENNReal.ofReal (D*G) := by
    refine (anc hl β B y Q s F J).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hD))
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (mom t (by omega) (by linarith)) (B.weight_nonneg _)
  have ts : tr (shortTagEnergy M hl η Q s) ≤ ENNReal.ofReal ((U+V)*G) := by
    refine (old hl β B y Q s F J).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [G]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    calc _ ≤ p t*(U*g t+V*g t) := mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (mom t (by omega) (by linarith)) hU)
            (mul_le_mul_of_nonneg_left (kin t) hV)) (B.weight_nonneg _)
      _ = _ := by ring
  obtain ⟨ef,efin⟩ := field_collar_enlarge B η y rb
  have er : E r ≤ ENNReal.ofReal (E b).toReal := ef.trans_eq (ENNReal.ofReal_toReal efin).symm
  have ls : tr (fun j => smearedTagEnergy B.toGibbsCell η Q s j i) ≤ ENNReal.ofReal (5*(q+z*(E b).toReal)) := by
    refine (long M l hl β B y ha m J F s (by linarith) fitA (by linarith) Q).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5),ENNReal.ofReal_add q0 (mul_nonneg z0 ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul z0,ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl er))
  refine (shellCoulombMass_split B η hη ha fitA Q s F J).trans
    ((mul_le_mul' le_rfl (add_le_add (add_le_add ls ns) ts)).trans ?_)
  have E0 := ENNReal.toReal_nonneg (a := E b)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 5*(q+z*(E b).toReal)) (mul_nonneg hD G0),
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg (add_nonneg hU hV) G0),
    show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  apply ENNReal.ofReal_le_ofReal
  change 3*((5*(q+z*(E b).toReal)+D*G)+(U+V)*G) ≤ 15*q+C*(G+(E b).toReal)
  calc _ = 15*q+3*(D+U+V)*G+(15*z)*(E b).toReal := by ring
    _ ≤ 15*q+C*G+C*(E b).toReal := add_le_add
      (add_le_add_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : 3*(D+U+V) ≤ C) G0) _)
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : 15*z ≤ C) E0)
    _ = _ := by ring

end ThermalCrystals.Interacting
