import ThermalCrystals.PhysicalSpectatorW2Base
import ThermalCrystals.PhysicalSpectatorWeightedRemoval

/-! # Loss of physical donor occupation under quartic spectator damping

The cost is the original eigenket's one-body local cutoff count. The estimate
is uniform in the number of particles and sums over the allowed spin rows.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Tag := Cell × Fin 2
private abbrev Config (N : ℕ) := Fin N → Tag
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

def localWeight {N : ℕ} (a : C(Tag,ℝ)) (q : Config N) := ∑ i, a (q i)^2

private theorem int_weight {N : ℕ} (S : Lattice) (z : SpaceSpinL2 S N) (g : Config N → ℝ)
    (hg : Continuous g) (hpos : ∀ q, 0 ≤ g q) :
    Integrable (fun q => g q*‖z q‖^2) (fermionConfigMeasure S N) := by
  have sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).1 (Lp.memLp z)
  obtain ⟨C,hC⟩ := hg.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  exact (sq.const_mul C).mono' (hg.aestronglyMeasurable.mul sq.aestronglyMeasurable)
    (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (mul_nonneg (hpos q) (sq_nonneg _))]; exact
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC q)) (sq_nonneg _))

theorem localWeight_integrable (S : Lattice) {N : ℕ} (a : C(Tag,ℝ)) (z : SpaceSpinL2 S N) :
    Integrable (fun q => localWeight a q*‖z q‖^2) (fermionConfigMeasure S N) :=
  int_weight S z _ (continuous_finsetSum _ fun i _ => (a.continuous.comp (continuous_apply i)).pow 2)
    (fun q => Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem localWeight_eq_tag (S : Lattice) {n : ℕ} (a : C(Tag,ℝ)) (z : FermionSpace S (n+1)) :
    (∫ q, localWeight a q*‖z.val q‖^2 ∂fermionConfigMeasure S (n+1)) =
      (n+1:ℝ)*‖timesAmplitude S n a z.val‖^2 := by
  let μ := fermionConfigMeasure S (n+1)
  have cap (i : Fin (n+1)) := int_weight S z.val (fun q => a (q i)^2)
    ((a.continuous.comp (continuous_apply i)).pow 2) (fun _ => sq_nonneg _)
  have one : ‖timesAmplitude S n a z.val‖^2 = ∫ q, a (q 0)^2*‖z.val q‖^2 ∂μ := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [timesAmplitude_ae S n a z.val] with q hq
    rw [hq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [localWeight,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => cap i),one]
  simp only [tag_integral_eq S a z.val z.property,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,μ]

theorem donor_damping_loss (S : Lattice) {n : ℕ} (a : C(Tag,ℝ)) (u : Mode S) (hu : ‖u‖ = 1)
    {ε : ℝ} (he : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (shape : ∀ t : Tag, a t = h (pos t.1)^2) (ψ : FermionSpace S (n+2)) :
    let z := (createMode u).adjoint ψ
    ‖z‖^2 - 2*ε*(∫ q, localWeight a q*‖ψ.val q‖^2 ∂fermionConfigMeasure S (n+2)) ≤
      ‖sectorDamping S (n+1) he hh hp z‖^2 := by
  intro z
  let μ := fermionConfigMeasure S (n+1)
  let J := sectorDamping S (n+1) he hh hp
  have count (q : Config (n+1)) : localWeight a q = ∑ i, h (pos (q i).1)^4 := by
    simp only [localWeight,shape,← pow_mul]
  have nn (q : Config (n+1)) : 0 ≤ localWeight a q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have localBound : (∫ q, localWeight a q*‖z.val q‖^2 ∂μ) ≤
      ∫ q, localWeight a q*‖ψ.val q‖^2 ∂fermionConfigMeasure S (n+2) := by
    rw [localWeight_eq_tag,localWeight_eq_tag]
    simpa only [Nat.cast_add,Nat.cast_one] using donor_removal_local_count S a u hu ψ
  have square (v : SpaceSpinL2 S (n+1)) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have point : ∀ᵐ q ∂μ, ‖z.val q‖^2-2*ε*(localWeight a q*‖z.val q‖^2) ≤ ‖(J z).val q‖^2 := by
    filter_upwards [sectorDamping_ae S he hh hp z] with q hq
    change _ ≤ ‖(sectorDamping S (n+1) he hh hp z).val q‖^2
    rw [hq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have exp : (spectatorWeight ε h (fun i => pos (q i).1))^2 = Real.exp (-2*ε*localWeight a q) := by
      rw [spectatorWeight,pow_two,← Real.exp_add,count]
      congr 1; ring
    rw [exp]
    have lower := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2*ε*localWeight a q)) (sq_nonneg ‖z.val q‖)
    linarith only [lower]
  have total := integral_mono_ae ((square z.val).sub ((localWeight_integrable S a z.val).const_mul (2*ε))) (square (J z).val) point
  simp only [Pi.sub_apply] at total
  rw [integral_sub (square z.val) ((localWeight_integrable S a z.val).const_mul (2*ε)),integral_const_mul,
    ← lp_norm_sq,← lp_norm_sq] at total
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left localBound (by positivity)) _).trans total

end ThermalCrystals.PhysicalSpectator
