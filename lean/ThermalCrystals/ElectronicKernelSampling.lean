module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights

/-! The Coulomb energy of the electrons for Green functions that agree almost everywhere or differ
by a constant. -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Interacting

theorem quasiMeasurePreserving_position_sub (S : Lattice) (a : Cell) :
    QuasiMeasurePreserving (fun x : Cell × Fin 2 => x.1 - a) (spaceSpinMeasure S) μcell := by
  have h : MeasurePreserving (fun p : Cell => p + -a) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_right _ _
  have hp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  have p : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) μcell :=
    ⟨measurable_fst.aemeasurable, hp.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  simpa only [sub_eq_add_neg, Function.comp_def] using h.quasiMeasurePreserving.comp p

theorem quasiMeasurePreserving_pair_difference (S : Lattice) {N : ℕ} (i j : Fin N) (hne : j ≠ i) :
    QuasiMeasurePreserving (fun x : Fin N → Cell × Fin 2 => (x i).1 - (x j).1)
      (fermionConfigMeasure S N) μcell := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    let f := fun t : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => t.1.1 - (t.2 k).1
    have hf : QuasiMeasurePreserving f ((spaceSpinMeasure S).prod (fermionConfigMeasure S n)) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => quasiMeasurePreserving_position_sub S (y k).1)
    exact hf.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S) i).quasiMeasurePreserving

/-- If two kernels agree almost everywhere on the cell, their Coulomb energies agree for almost
every configuration. -/
theorem coulomb_congr_ae {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G H : Cell → ℝ} (h : G =ᵐ[μcell] H) :
    coulomb M l hl G =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)] coulomb M l hl H := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let pos (j : Fin 3 → Fin l) (a : M.Site) := toCell (toCoord S (M.nuclearPosition l j a))
  have hn (i : Fin N) (j a) := ((quasiMeasurePreserving_position_sub S (pos j a)).comp
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => spaceSpinMeasure S) i)).ae_eq_comp h
  have hp (i j : Fin N) : ∀ᵐ x ∂fermionConfigMeasure S N, j < i →
      G ((x i).1 - (x j).1) = H ((x i).1 - (x j).1) := by
    by_cases hij : j < i
    · exact ((quasiMeasurePreserving_pair_difference S i j hij.ne).ae_eq_comp h).mono fun x hx _ => hx
    · exact ae_of_all _ fun _ h => (hij h).elim
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (hp i)),
    ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ae_all_iff.2 (hn i j)))] with x hx hy
  unfold coulomb
  apply congrArg₂ (fun a b : ℝ => a-b)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      hx i j (Finset.mem_Iio.mp hj)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun a _ => congrArg (M.charge a * ·) (hy i j a)

/-- The Gibbs law is absolutely continuous with respect to the volume on configurations. -/
theorem GibbsCell.configurationLaw_ac {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1 ≤ l} (B : GibbsCell M β l hl) :
    B.configurationLaw ≪ fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) :=
  Measure.absolutelyContinuous_sum_left fun _ =>
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

private theorem pair_count (N : ℕ) (c : ℝ) :
    (∑ i : Fin N, ∑ _j ∈ Finset.Iio i, c) = (N : ℝ) * (N-1 : ℝ) * c / 2 := by
  simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ] at *
    rw [ih]
    ring

theorem coulomb_add {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G H : Cell → ℝ) (x : Fin (M.q*l^3) → Cell × Fin 2) :
    coulomb M l hl (G+H) x = coulomb M l hl G x + coulomb M l hl H x := by
  classical
  let _ := M.fintypeSite
  simp only [coulomb, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- A constant kernel `c` gives the Coulomb energy `-c N (N + 1) / 2` in a neutral cell with `N`
electrons. -/
theorem coulomb_constant {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (c : ℝ) (x : Fin (M.q*l^3) → Cell × Fin 2) :
    let N := ((M.q*l^3 : ℕ) : ℝ)
    coulomb M l hl (fun _ => c) x = -c*N*(N+1)/2 := by
  classical
  let _ := M.fintypeSite
  intro N
  unfold coulomb
  simp_rw [← Finset.sum_mul]
  rw [pair_count, show (∑ _j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a) = N from M.supercell_charge_eq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [N]
  ring

end ThermalCrystals.Interacting
