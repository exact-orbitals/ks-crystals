import ThermalCrystals.Ground.EmptyShellGreen
import ThermalCrystals.Ground.TwoColumn

/-! # The frozen two-tag conducting-Ewald interaction -/

noncomputable section

open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Configuration-dependent energy of an arbitrary number of labelled particles with the
physical pair convention and a one-particle attraction `W`. -/
private def labelledEnergy {n : ℕ} (G W : Cell → ℝ) (q : Fin n → Cell × Fin 2) : ℝ :=
  (∑ i, ∑ j ∈ Finset.Iio i, G ((q i).1 - (q j).1)) - ∑ i, W (q i).1

private theorem labelledEnergy_cons {n : ℕ} (G W : Cell → ℝ) (t : Cell × Fin 2)
    (q : Fin n → Cell × Fin 2) :
    labelledEnergy G W (Fin.cons t q) =
      (∑ i, G ((q i).1 - t.1)) - W t.1 + labelledEnergy G W q := by
  classical
  have hs {m : ℕ} (i : Fin m) (h : Fin m → ℝ) :
      (∑ j ∈ Finset.Iio i, h j) = ∑ j, if j < i then h j else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext j; simp
  simp only [labelledEnergy, hs, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff, ite_false, ite_true,
    Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
  ring

/-- The tag-dependent part other than the selected pair. This includes the potential of
every other electron and of every nucleus. -/
def twoHoleTaggedPotential {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) {n : ℕ} (q : Fin n → Cell × Fin 2) (x : Cell) : ℝ :=
  letI := M.fintypeSite
  (∑ i, G ((q i).1 - x)) -
    ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (x - nucleusCell M l hl j a)

/-- The physical Coulomb potential on the `N−2` fibre with both tags frozen. -/
def twoHoleFrozenCoulomb {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {n : ℕ} (hN : M.q * l^3 = n+2) (G : Cell → ℝ) (x y : Cell)
    (q : Fin n → Cell × Fin 2) : ℝ :=
  coulomb M l hl G (twoTagJoin hN (((x, 0), (y, 0)), q))

private theorem twoTagJoin_labelledEnergy {N n : ℕ} (hN : N = n+2) (G W : Cell → ℝ)
    (x y : Cell × Fin 2) (q : Fin n → Cell × Fin 2) :
    labelledEnergy G W (twoTagJoin hN ((x,y),q)) =
      G (y.1-x.1) + ((∑ i, G ((q i).1-x.1)) - W x.1) +
        ((∑ i, G ((q i).1-y.1)) - W y.1) + labelledEnergy G W q := by
  subst N
  have hc : twoTagJoin (N := n + 2) rfl ((x,y),q) = Fin.cons x (Fin.cons y q) := by
    funext i
    change tagJoin (n := n+1) rfl (x, tagJoin (n := n) rfl (y,q)) i = _
    have ht : tagJoin (n := n) rfl (y,q) = Fin.cons y q := by
      funext k
      exact tagJoin_apply rfl (y,q) k
    rw [tagJoin_apply, ht]
    rfl
  rw [hc, labelledEnergy_cons, labelledEnergy_cons, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- All four choices of the two selected spins have the same frozen potential. -/
theorem coulomb_twoTagJoin_spin {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {n : ℕ} (hN : M.q * l^3 = n+2) (G : Cell → ℝ) (x y : Cell)
    (σ τ : Fin 2) (q : Fin n → Cell × Fin 2) :
    coulomb M l hl G (twoTagJoin hN (((x,σ),(y,τ)),q)) =
    twoHoleFrozenCoulomb M l hl hN G x y q := by
  let _ := M.fintypeSite
  let W (z : Cell) := ∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (z - nucleusCell M l hl j a)
  change labelledEnergy G W _ = labelledEnergy G W _
  rw [twoTagJoin_labelledEnergy, twoTagJoin_labelledEnergy]

/-- The smooth Green representative reproduces the physical configuration potential on
the actual two-tag product measure, with both spins retained. -/
theorem twoHoleFrozenCoulomb_ae {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {n : ℕ} (hN : M.q * l^3 = n+2) {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) :
    let S := Λ.supercell l hl
    ∀ᵐ p ∂((spaceSpinMeasure S).prod (spaceSpinMeasure S)).prod (fermionConfigMeasure S n),
      twoHoleFrozenCoulomb M l hl hN g.value p.1.1.1 p.1.2.1 p.2 =
        coulomb M l hl G (twoTagJoin hN p) := by
  let S := Λ.supercell l hl
  have h := (measurePreserving_twoTagJoin S hN).quasiMeasurePreserving.ae
    (coulomb_congr_ae M l hl g.ae_eq)
  filter_upwards [h] with p hp
  obtain ⟨⟨⟨x,σ⟩,⟨y,τ⟩⟩,q⟩ := p
  exact (coulomb_twoTagJoin_spin M l hl hN g.value x y σ τ q).symm.trans hp

/-- Extensions of the regular part of the own nuclear interaction in a physical displacement
chart. This definition fixes its value at the nuclear site. -/
def twoHoleOwnRegular {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (z : Phys) : ℝ := g.harmonicPart z + (2 * Real.pi / (3 * S.vol)) * ‖z‖ ^ 2

theorem twoHoleOwnRegular_smooth {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G) :
    ContDiffOn ℝ ∞ (twoHoleOwnRegular g) (ball 0 (greenInjectivityRadius S)) :=
  g.harmonicSmooth.add (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn

theorem twoHoleOwnRegular_expansion {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    {z : Phys} (hz : z ∈ ball 0 (greenInjectivityRadius S)) (hne : z ≠ 0) :
    S.lift g.value z = ‖z‖⁻¹ + twoHoleOwnRegular g z := by
  rw [g.expansion _ hz hne, twoHoleOwnRegular]
  ring

/-- The amount to add to the frozen attraction when removing its own bare pole, including
the correction at the single site where the Green representative has arbitrary value. -/
def twoHolePoleCorrection {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (z : Phys) : ℝ := S.lift g.value z - twoHoleOwnRegular g z

theorem twoHolePoleCorrection_offSite {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    {z : Phys} (hz : z ∈ ball 0 (greenInjectivityRadius S)) (hne : z ≠ 0) :
    twoHolePoleCorrection g z = ‖z‖⁻¹ := by
  rw [twoHolePoleCorrection, twoHoleOwnRegular_expansion g hz hne]
  ring

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl

/-- The physical regular potential for two frozen tags at displacements `x,y` from
`c,R`. The charges `Z,ζ` denote the respective own nuclear charges, with `Z=0` at an
interstitial centre. The constant ionic energy cancels in the ground-energy subtraction. -/
def twoHoleRegularPotential {n : ℕ} (hN : M.q * l^3 = n+2)
    (g : GreenLocalRepresentative S E.cell.green) (c R : Cell) (Z ζ : ℝ) (x y : Phys)
    (q : Fin n → Cell × Fin 2) : ℝ :=
  twoHoleFrozenCoulomb M l hl hN g.value (c + toCell (toCoord S x)) (R + toCell (toCoord S y)) q +
    Z * twoHolePoleCorrection g x + ζ * twoHolePoleCorrection g y - E.groundEnergy

end GroundCell
end ThermalCrystals.Ground
