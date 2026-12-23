module

public import ThermalCrystals.ForceBalanceFoldedSobolevOrbits
public import ThermalCrystals.ForceBalanceTagSquareLaw
public import ThermalCrystals.FoldedDensityWeights
public import ThermalCrystals.FourierCoefficients

/-! # The density of one electron is in `L³` -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- The `L³` norm of the density of electron `i` in an `H¹` function is at most a constant times
its squared norm plus its kinetic energy in this electron. The constant does not depend on the
supercell and the number of electrons. -/
theorem tag_square_cubic (L : Lattice) :
    ∃ C > (0:ℝ), ∀ {N l : ℕ} (hl : 1≤l) (i : Fin N) (u : SpaceSpinL2 (L.supercell l hl) N),
      sectorMemH1 (L.supercell l hl) u →
      let S := L.supercell l hl
      let D := tagSquareDensity L hl i u
      let E := fun p : SectorSpin N × SectorFreq N => (1+S.kin 0 (p.2 i))*‖sectorCoeff S u p.1 p.2‖^2
      MemLp D 3 μcell ∧ lpNorm D 3 μcell ≤ C*∑' p, E p := by
  classical
  obtain ⟨B,Bpos,orb⟩ := folded_orbit_cubic
  let K := 19+2*(kinCoercConst L)⁻¹
  have Kpos : 0<K := by dsimp only [K]; have hc := kinCoercConst_pos L; positivity
  refine ⟨B*K,mul_pos Bpos Kpos,?_⟩
  intro N l hl i u hu S D E
  let I := SectorSpin N × SectorFreq N
  let a (p : I) := sectorCoeff S u p.1 p.2
  let b (p : I) := tagQuotient l (p.2 i)
  let τ (k : Mode) (p : I) : I := (p.1,p.2+Pi.single i (l • k))
  have zero (p : I) : τ 0 p=p := by simp [τ]
  have add (k m : Mode) (p : I) : τ k (τ m p)=τ (k+m) p := by
    simp only [τ,smul_add,Pi.single_add]
    congr 1
    abel
  have step (k : Mode) (p : I) : b (τ k p)=b p+k := by
    simp only [τ,b,Pi.add_apply,Pi.single_eq_same,tagQuotient_shift hl]
  let w (p : I) := modeWeight (b p)*‖a p‖^2
  have q (p : I) : w p ≤ K*E p :=
    (mul_le_mul_of_nonneg_right (quotient_weight_kinetic L hl (p.2 i)) (sq_nonneg _)).trans_eq (by dsimp only [K,E,a]; ring)
  have e0 p : 0≤E p := mul_nonneg (by linarith [kin_nonneg S 0 (p.2 i)]) (sq_nonneg _)
  have Es : Summable E := by
    rw [summable_prod_of_nonneg e0]
    refine ⟨fun s => ?_,(hasSum_fintype _).summable⟩
    refine Summable.of_nonneg_of_le (fun n => e0 (s,n)) (fun n => ?_) (hu s)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have kin := Finset.single_le_sum (f:=fun j => S.kin 0 (n j)) (fun j _ => kin_nonneg S 0 (n j)) (Finset.mem_univ i)
    change 1+S.kin 0 (n i) ≤ 1+2*sectorSymbol S n
    change S.kin 0 (n i) ≤ sectorSymbol S n at kin
    linarith [sectorSymbol_nonneg S n]
  have ws := Summable.of_nonneg_of_le (fun p => mul_nonneg (modeWeight_pos _).le (sq_nonneg _)) q (Es.mul_left K)
  obtain ⟨_,int,raw⟩ := tagSquareLaw_data L hl i u
  have hr (k : Mode) : HasSum (fun p : I => conj (a (τ k p))*a p) (coeff (fun x => (D x:ℂ)) (-k)) :=
    (raw k) ▸ tagCross_hasSum S i (l • k) u u
  obtain ⟨m,bd⟩ := orb b τ zero add step a _ int.ofReal ws hr
  have same : eLpNorm D 3 μcell = eLpNorm (fun x => (D x:ℂ)) 3 μcell :=
    eLpNorm_congr_norm_ae int.1 m.aestronglyMeasurable (ae_of_all _ fun x => (Complex.norm_real _).symm)
  refine ⟨same.trans_lt m.eLpNorm_lt_top,(congrArg ENNReal.toReal same).le.trans (bd.trans ?_)⟩
  calc
    B*∑' p, w p ≤ B*∑' p, K*E p := mul_le_mul_of_nonneg_left (ws.tsum_le_tsum q (Es.mul_left K)) Bpos.le
    _ = _ := by rw [tsum_mul_left]; ring

end ThermalCrystals.ForceBalance
