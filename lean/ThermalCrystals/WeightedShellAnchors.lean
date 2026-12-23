module

public import ThermalCrystals.WeightedShellLongField
public import ThermalCrystals.TaggedHessianAnchors

/-!
# Orbitals with disjoint supports in a small cube

For each cube there are normalized orbitals with a common spin and disjoint supports. Their number
is twice the bound `K` of the electron count, and the side of the cube is a negative power of `K`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator

/-- The number of cubes of side `h` that cover `[-R, R]³` is at most a constant times `h⁻³`. -/
theorem shell_labels_card_le {R h h₀ : ℝ} (hR : 0 ≤ R) (hh : 0 < h) (hsmall : h ≤ h₀) :
    ((labels R h).card : ℝ) ≤ (2*R+2*h₀)^3 * h⁻¹^3 := by
  let L := Finset.Icc ⌊-R/h⌋ ⌊R/h⌋
  have ordered : ⌊-R/h⌋ ≤ ⌊R/h⌋ := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
  have cast : (L.card : ℝ) = (⌊R/h⌋ : ℝ) + 1 - (⌊-R/h⌋ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le (a := ⌊-R/h⌋) (b := ⌊R/h⌋) (by omega)
  have side : (L.card : ℝ) ≤ (2*R+2*h₀)*h⁻¹ := by
    rw [cast, ← div_eq_mul_inv]
    apply (le_div_iff₀ hh).mpr
    have up := (le_div_iff₀ hh).mp (Int.floor_le (R/h))
    have low := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (-R/h))
    nlinarith
  change (((Fintype.piFinset fun _ : Fin 3 => L).card : ℕ) : ℝ) ≤ _
  rw [Fintype.card_piFinset_const, Nat.cast_pow, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) side 3

/-- The powers of the inverse side of the cubes as powers of `K`. -/
theorem weightedShellSpacing_inv_pow {K : ℝ} (hK : 0 < K) (h₀ : ℝ) (m d : ℕ) :
    (weightedShellSpacing h₀ K m)⁻¹^d =
      h₀⁻¹^d * K^(((m:ℝ)+2)*d/2) := by
  have sqrt_id : Real.sqrt (K^m) = K^((m:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast K m, ← Real.rpow_mul hK.le]
    congr 1
    ring
  have base : (weightedShellSpacing h₀ K m)⁻¹ = h₀⁻¹ * K^(((m:ℝ)+2)/2) := by
    rw [weightedShellSpacing, inv_div, div_eq_mul_inv, inv_div, div_eq_mul_inv, sqrt_id,
      show ((m:ℝ)+2)/2 = (m:ℝ)/2+1 by ring, Real.rpow_add hK, Real.rpow_one]
    ring
  rw [base, mul_pow, ← Real.rpow_natCast (K^_) d, ← Real.rpow_mul hK.le]
  congr 2
  ring

/-- Normalized orbitals with spin `s` and disjoint supports in the ball of radius `4h` about `z`. -/
structure WeightedCubeAnchors (S : Lattice) (s : Fin 2) (z : Phys) (h : ℝ) (J : ℕ) where
  g : Fin J → Lp ℂ 2 (spaceSpinMeasure S)
  domain : ∀ i, sectorMemH2 S (oneElectron S (g i))
  support : Fin J → Set Cell
  unit : ∀ i, ‖g i‖ = 1
  spin : ∀ i, modeSpin s (g i)
  measurable : ∀ i, MeasurableSet (support i)
  subset_ball : ∀ i, support i ⊆ greenProjection S '' closedBall z (4*h)
  vanishes : ∀ i, ∀ᵐ t ∂spaceSpinMeasure S, t.1 ∉ support i → g i t = 0
  disjoint : Pairwise fun i j => Disjoint (support i) (support j)

/-- For `K = 4·2ʲ` there are `2K` orbitals in each cube. With the weight `K^m` and the number of
cubes, the kinetic term is at most a constant times `K` to the power `m + 7(m+2)/2 + 4/3`, and the
density term, with an additional factor `K³`, at most a constant times `K` to the power `m + 3 +
3(m+2)`. -/
theorem weighted_shell_anchor_costs {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) :
    ∃ A ≥ (0:ℝ), ∀ (S : Lattice) (s : Fin 2) (y : Phys) (j m : ℕ) (c : FourierMode),
      let K := 4*(2:ℝ)^j
      let h := weightedShellSpacing h₀ K m
      let J := 8*2^j
      4*h₀ < greenInjectivityRadius S →
      ∃ Q : WeightedCubeAnchors S s (y + center h c) h J,
        (∀ i, K^m * ((labels R h).card : ℝ) * ‖kineticOrbital S (Q.g i) (Q.domain i)‖^2 ≤
          A * K^((m:ℝ) + 7*(m+2)/2 + 4/3)) ∧
        (∀ᵐ t ∂spaceSpinMeasure S, K^m * ((labels R h).card : ℝ) * K^3 *
          ((J:ℝ)⁻¹ * ∑ i, ‖Q.g i t‖^2) ≤ A * K^((m:ℝ)+3+3*(m+2))) := by
  obtain ⟨C,hC,fam⟩ := exists_newOrbitals
  let width := (2*R+2*h₀)^3
  let Akin := width * C * (2:ℝ)^(4/3:ℝ) * h₀⁻¹^7
  let Adens := width * C * h₀⁻¹^6
  have hw : 0 ≤ width := by dsimp [width]; positivity
  refine ⟨max Akin Adens, ?_, ?_⟩
  · apply le_trans _ (le_max_right ..)
    dsimp [Adens]; positivity
  intro S s y j m c K h J fit
  have hK : 1 ≤ K := by
    dsimp [K]; have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j); linarith
  have pos := zero_lt_one.trans_le hK
  have hr : 1 ≤ Real.sqrt (K^m) := by simpa using Real.sqrt_le_sqrt (one_le_pow₀ hK (n := m))
  have hh : 0 < h := div_pos (div_pos hh₀ (zero_lt_one.trans_le hr)) pos
  have small : h ≤ h₀ := (div_le_self (div_nonneg hh₀.le (Real.sqrt_nonneg _)) hK).trans
    (div_le_self hh₀.le hr)
  have Jval : (J:ℝ) = 2*K := by dsimp [J,K]; push_cast; ring
  obtain ⟨g,U,spec,disj,dens⟩ := fam S s (y+center h c) J (by dsimp [J]; positivity) h hh (by linarith)
  let Q : WeightedCubeAnchors S s (y+center h c) h J :=
    ⟨g, fun i => (spec i).2.2.2.2.2.choose, U, fun i => (spec i).1,
      fun i => (spec i).2.1, fun i => (spec i).2.2.1, fun i => (spec i).2.2.2.1,
      fun i => (spec i).2.2.2.2.1, disj⟩
  have card := shell_labels_card_le hR hh small
  change ((labels R h).card : ℝ) ≤ width*h⁻¹^3 at card
  refine ⟨Q, ?_, ?_⟩
  · intro i
    have kinetic_bound : ‖kineticOrbital S (Q.g i) (Q.domain i)‖^2 ≤ C*h⁻¹^4*(J:ℝ)^(4/3:ℝ) :=
      (spec i).2.2.2.2.2.choose_spec
    calc
      _ ≤ K^m * (width*h⁻¹^3) * (C*h⁻¹^4*(J:ℝ)^(4/3:ℝ)) := by gcongr
      _ = width*C*(2:ℝ)^(4/3:ℝ) * h⁻¹^7 * (K^m * K^(4/3:ℝ)) := by
        rw [Jval, Real.mul_rpow (by norm_num) pos.le]; ring
      _ = Akin * K^((m:ℝ) + 7*(m+2)/2 + 4/3) := by
        rw [weightedShellSpacing_inv_pow pos, ← Real.rpow_natCast K m]
        dsimp only [Akin]
        rw [show (m:ℝ)+7*(m+2)/2+4/3 = ((m:ℝ)+2)*7/2+(m+4/3) by ring,
          Real.rpow_add pos, Real.rpow_add pos]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg pos.le _)
  · filter_upwards [dens] with t ht
    calc
      _ ≤ K^m * (width*h⁻¹^3) * K^3 * (C*h⁻¹^3) := by
        change _ * ((J:ℝ)⁻¹ * ∑ i, ‖g i t‖^2) ≤ _
        gcongr
      _ = width*C*h⁻¹^6 * (K^m * K^3) := by ring
      _ = Adens * K^((m:ℝ)+3+3*(m+2)) := by
        rw [weightedShellSpacing_inv_pow pos, ← Real.rpow_natCast K m, ← Real.rpow_natCast K 3]
        dsimp only [Adens]
        rw [show (m:ℝ)+3+3*(m+2) = ((m:ℝ)+2)*6/2 + ((m:ℝ)+3) by ring,
          Real.rpow_add pos, Real.rpow_add pos]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pos.le _)

end ThermalCrystals.Interacting
