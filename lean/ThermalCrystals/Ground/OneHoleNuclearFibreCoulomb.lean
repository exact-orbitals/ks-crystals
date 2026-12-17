import ThermalCrystals.Ground.OneHoleNuclearVacancyShift
import ThermalCrystals.Ground.TwoHoleInsertionLimit
import ThermalCrystals.PhysicalSpectatorRelocationSplit

/-! # The signed replacement on the one-hole fibre

The tag remains at c. The promoted spectator ranges over the nuclear
chart. Its potential contains the full nuclear term, the other electrons
and the repulsion from c. The spectator-only energy cancels exactly in
a replacement difference. Fixed-cell integrability is used only to form
the commutator, never to estimate its uniform size.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator Transport
open private qmp_pair_diff from ThermalCrystals.Ground.EmptyShellGreen
open private pair_sum_perm from ThermalCrystals.PhysicalSpectatorCoulombAssembly
open private truncFermion from ThermalCrystals.Ground.TwoHoleInsertionLimit

private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {n : ℕ}
local notation "S" => Λ.supercell l hl
local notation "Ferm" => FermionSpace S n

/-- On the full spectator sector this is definitionally the frozen
potential in the residual, including the ground energy subtraction. -/
def oneHoleNuclear_fibrePotential (E : GroundCell M l hl) (c : Phys) (q : SectorConfig n) : ℝ :=
  relocPairEnergy E.cell.green (nuclearPotential M l hl E.cell.green) q +
    (∑ i, E.cell.green ((q i).1 - cellPoint S c)) - E.groundEnergy

private theorem fibre_perm (E : GroundCell M l hl) (c : Phys) (π : Equiv.Perm (Fin n)) :
    ∀ᵐ q ∂fermionConfigMeasure S n,
      oneHoleNuclear_fibrePotential E c (q ∘ π) = oneHoleNuclear_fibrePotential E c q := by
  let G := E.cell.green
  have he (i j : Fin n) : ∀ᵐ q ∂fermionConfigMeasure S n,
      G ((q i).1 - (q j).1) = G ((q j).1 - (q i).1) := by
    by_cases h : j = i
    · subst j
      exact ae_of_all _ fun _ => rfl
    · filter_upwards [(qmp_pair_diff S i j h).ae (periodicGreen_ae_even E.cell.green_eq)]
        with q hq
      change G (-((q i).1 - (q j).1)) = G ((q i).1 - (q j).1) at hq
      rw [neg_sub] at hq
      exact hq.symm
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with q hq
  unfold oneHoleNuclear_fibrePotential relocPairEnergy
  exact congrArg (· - E.groundEnergy) (congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (pair_sum_perm (fun i j => G ((q i).1 - (q j).1)) hq π)
      (Equiv.sum_comp π (fun i => nuclearPotential M l hl G (q i).1)))
    (Equiv.sum_comp π (fun i => G ((q i).1 - cellPoint S c))))

private theorem fibre_action (E : GroundCell M l hl) (c : Phys) (u : Ferm)
    (hu : sectorMemH2 S u.val) :
    ∃ W : Ferm, W.val =ᵐ[fermionConfigMeasure S n] fun q =>
      (oneHoleNuclear_fibrePotential E c q : ℂ) * u.val q := by
  classical
  let _ := M.fintypeSite
  have hm : MemLp (fun q => (oneHoleNuclear_fibrePotential E c q : ℂ) * u.val q)
      2 (fermionConfigMeasure S n) := by
    let pair (i j : Fin n) (q : SectorConfig n) :=
      (E.cell.green ((q i).1 - (q j).1) : ℂ) * u.val q
    let ion (i : Fin n) (t : Fin 3 → Fin l) (a : M.Site) (q : SectorConfig n) :=
      (M.charge a : ℂ) * ((E.cell.green ((q i).1 - nucleusCell M l hl t a) : ℂ) * u.val q)
    have hp (i j : Fin n) (h : j < i) : MemLp (pair i j) 2 (fermionConfigMeasure S n) :=
      memLp_green_pair_mul E.cell.green_eq i j h.ne u.val hu
    have hi (i : Fin n) (t : Fin 3 → Fin l) (a : M.Site) :
        MemLp (ion i t a) 2 (fermionConfigMeasure S n) :=
      (memLp_green_sub_const_mul E.cell.green_eq i (nucleusCell M l hl t a) u.val hu).const_mul _
    have pairs := memLp_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => memLp_finsetSum (Finset.Iio i)
      fun j hj => hp i j (Finset.mem_Iio.mp hj)
    have ions := memLp_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      memLp_finsetSum Finset.univ fun t _ => memLp_finsetSum Finset.univ fun a _ => hi i t a
    have tag := memLp_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      memLp_green_sub_const_mul E.cell.green_eq i (cellPoint S c) u.val hu
    refine (((pairs.sub ions).add tag).sub
      ((Lp.memLp u.val).const_mul (E.groundEnergy : ℂ))).ae_eq (.of_forall fun q => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, oneHoleNuclear_fibrePotential, relocPairEnergy,
      nuclearPotential, pair, ion, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, sub_mul, add_mul, Finset.sum_mul, mul_assoc]
  let w := hm.toLp _
  refine ⟨(FermionSpace S n).orthogonalProjectionOnto w, ?_⟩
  have h := projection_mul_ae (oneHoleNuclear_fibrePotential E c) (fibre_perm E c)
    u.val w hm.coeFn_toLp
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u] at h
  exact h

private theorem fibre_inner (E : GroundCell M l hl) (c : Phys) (u v U V : Ferm)
    (hu : U.val =ᵐ[fermionConfigMeasure S n] fun q =>
      (oneHoleNuclear_fibrePotential E c q : ℂ) * u.val q)
    (hv : V.val =ᵐ[fermionConfigMeasure S n] fun q =>
      (oneHoleNuclear_fibrePotential E c q : ℂ) * v.val q) :
    inner ℂ U v = inner ℂ u V := by
  change inner ℂ U.val v.val = inner ℂ u.val V.val
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with q hq hq'
  simp [hq, hq', RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]

/-- The Coulomb commutator exists on the actual gated vector. The second
output identifies it on graph tests by the signed two-position kernel. -/
theorem oneHoleNuclear_fibre_commutator (E : GroundCell M l hl) (c : Phys)
    (f g : Lp ℂ 2 (spaceSpinMeasure S)) (unit : ‖g‖ = 1)
    (v Vv : Ferm)
    (hVv : Vv.val =ᵐ[fermionConfigMeasure S n] fun q =>
      (oneHoleNuclear_fibrePotential E c q : ℂ) * v.val q)
    (hd : sectorMemH2 S (taggedReplacement S f g n v).val) :
    let A := taggedReplacement S f g n
    ∃ C : Ferm,
      ((C + A Vv).val =ᵐ[fermionConfigMeasure S n] fun q =>
        (oneHoleNuclear_fibrePotential E c q : ℂ) * (A v).val q) ∧
      ∀ x : Ferm, sectorMemH2 S x.val → inner ℂ x C =
        replacementKernel S f g (oneHoleNuclear_fibrePotential E c) x v := by
  intro A
  obtain ⟨W, hW⟩ := fibre_action E c (A v) hd
  refine ⟨W - A Vv, by rw [sub_add_cancel]; exact hW, ?_⟩
  intro x hx
  obtain ⟨U, hU⟩ := fibre_action E c x hx
  rw [inner_sub_right, ← fibre_inner E c x (A v) U W hU hW]
  have h := replacementKernel_eq S f g unit x v U Vv (oneHoleNuclear_fibrePotential E c) hU hVv
  simp only [← taggedReplacement_physical S f g unit n] at h
  exact h

/-- Any representation supplied by the relocation-column estimate agrees
with the strong difference. Only the two inner products are passed to
the limit. No continuity of a bare iterated integral is presumed. -/
theorem oneHoleNuclear_fibre_test_unique (C D : Ferm)
    (h : ∀ x : Ferm, sectorMemH2 S x.val → inner ℂ x C = inner ℂ x D) :
    C = D := by
  apply ext_inner_left ℂ
  intro x
  have hc (k : ℕ) : inner ℂ (truncFermion k x) C = inner ℂ (truncFermion k x) D := by
    apply h
    intro σ
    apply summable_of_ne_finset_zero (s := sectorCutoff n k)
    intro i hi
    simp [truncFermion, sectorCoeff_truncate, hi]
  have ht (y : Ferm) : Tendsto (fun k => inner ℂ (truncFermion k x) y)
      atTop (𝓝 (inner ℂ x y)) :=
    (sectorTruncate_tendsto_L2 S x.val).inner tendsto_const_nhds
  exact tendsto_nhds_unique ((ht C).congr hc) (ht D)

/-- The source is the original residual slice with no extra count or
particle factor. Alternation follows from that of the actual potential. -/
theorem oneHoleNuclear_fibre_source {E : GroundCell M l hl} {c : Phys}
    {z R : ColumnSpace S (spectators M l)} (hres : IsOneHoleSpectatorResidual E c z R)
    (k : ℕ) (σ : Fin 2) :
    columnSlice R k σ ∈ FermionSpace S (spectators M l) := by
  let u : FermionSpace S (spectators M l) := ⟨columnSlice z k σ, hres.opDomain.fermion k σ⟩
  have hu := hres.opDomain.memH2 k σ
  obtain ⟨Y, hY⟩ := fibre_action E c u hu
  have eq : columnSlice R k σ = sectorKinOp S u.val hu + Y.val := by
    apply Lp.ext
    filter_upwards [hres.slice_residual k σ, hY, Lp.coeFn_add (sectorKinOp S u.val hu) Y.val]
      with q hr hy ha
    change (sectorKinOp S u.val hu + Y.val) q = sectorKinOp S u.val hu q + Y.val q at ha
    rw [ha, hy]
    exact hr
  rw [eq]
  exact Submodule.add_mem _ (fermionKin_mem S u hu) Y.prop

end ThermalCrystals.Ground
