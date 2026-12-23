module

public import ThermalCrystals.Ground.EmptyShellPotential
public import ThermalCrystals.Ground.NucleiIsolated
public import ThermalCrystals.CellCoordinates

/-!
# The nuclei near a point and the potential of the tag

A chart is centered at a point `c` of `ℝ³`, a nucleus or not. If every nucleus other than `c` has at
least the distance `a` from `c` (`ChartSeparated`), then only the nucleus at `c` acts on a tag at
`c + x` through a kernel `K` of short range. Its charge is `centreCharge M c`, which is `0` if `c`
is not a nucleus. For a kernel that vanishes outside the ball of radius `b` and `‖x‖ + b ≤ a`, the
sum over all nuclei of the supercell is

`∑ j, ∑ s, M.charge s * greenPeriodize S K (greenProjection S (c + x) - nucleusCell M l hl j s)
  = centreCharge M c * K x`

(`nuclear_greenPeriodize_eq_centreCharge`).

The part of the Coulomb energy that depends on the position of the tag is `tagPotential`: the
repulsion by the spectators minus the attraction by the nuclei. The total nuclear charge is the
number of spectators plus one, so for a constant kernel `κ` it is `-κ` (`tagPotential_const`). -/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open Interacting


variable {Λ : Lattice}

/-! ## The distance to the other nuclei -/

/-- Every nucleus is at `c` or has at least the distance `a` from `c`. -/
def ChartSeparated (M : NeutralMotif Λ) (c : Phys) (a : ℝ) : Prop :=
  ∀ p, crystalNucleus M p = c ∨ a ≤ ‖c - crystalNucleus M p‖

/-- The charge of the nucleus at `c`, and `0` if there is no nucleus at `c`. -/
def centreCharge (M : NeutralMotif Λ) (c : Phys) : ℝ := by
  classical
  letI := M.fintypeSite
  exact ∑ s : M.Site, if ∃ n : Fin 3 → ℤ, crystalNucleus M ⟨s, n⟩ = c then M.charge s else 0

theorem centreCharge_nonneg (M : NeutralMotif Λ) (c : Phys) : 0 ≤ centreCharge M c := by
  classical
  unfold centreCharge
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · exact (M.charge_pos s).le
  · exact le_rfl

/-- The tag-dependent part `U(z; q)` of the Coulomb energy: tag–spectator repulsion minus
tag–nucleus attraction. `taggedCoulomb = tagPotential + spectatorCoulomb`
(`taggedCoulomb_split`). -/
def tagPotential (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  letI := M.fintypeSite
  (∑ k : Fin (spectators M l), G ((q k).1 - z)) -
    ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * G (z - nucleusCell M l hl j s)

theorem taggedCoulomb_eq_tagPotential_add (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (G : Cell → ℝ) (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2) :
    taggedCoulomb M l hl G z q = tagPotential M l hl G z q + spectatorCoulomb M l hl G q :=
  taggedCoulomb_split M l hl G z q

/-! ## Lattice sums -/

private theorem fromCoord_intCast_neg (S : Lattice) (n : Fin 3 → ℤ) :
    fromCoord S (fun i => (((-n) i : ℤ) : ℝ)) = -fromCoord S (fun i => (n i : ℝ)) := by
  rw [← fromCoord_neg]
  exact congrArg (fromCoord S) (funext fun i => by simp)

private theorem fromCoord_injective' (S : Lattice) : Function.Injective (fromCoord S) :=
  fun u v h => by simpa only [toCoord_fromCoord] using congrArg (toCoord S) h

private theorem greenProjection_sub' (S : Lattice) (u v : Phys) :
    greenProjection S u - greenProjection S v = greenProjection S (u - v) := by
  change toCell (toCoord S u) - toCell (toCoord S v) = toCell (toCoord S (u - v))
  rw [toCoord_sub, toCell_sub]

/-- The periodization at the projection of a reduced point, as a sum over lattice vectors. -/
private theorem greenPeriodize_toCell' (S : Lattice) (K : Phys → ℝ) (u : Fin 3 → ℝ) :
    greenPeriodize S K (toCell u) =
      ∑' m : Fin 3 → ℤ, K (fromCoord S u + fromCoord S (fun i => (m i : ℝ))) := by
  rw [greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  refine tsum_congr fun m => ?_
  rw [← fromCoord_add]
  rfl

/-- Periodization commutes with the reflection of the kernel. -/
theorem greenPeriodize_comp_neg (S : Lattice) (K : Phys → ℝ) (θ : Cell) :
    greenPeriodize S (fun w => K (-w)) θ = greenPeriodize S K (-θ) := by
  obtain ⟨v, rfl⟩ := toCell_surjective θ
  have hneg : -toCell v = toCell (-v) := by funext i; simp [toCell]
  rw [hneg, greenPeriodize_toCell', greenPeriodize_toCell',
    ← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have hm : (fun i : Fin 3 => (((Equiv.neg (Fin 3 → ℤ)) m i : ℤ) : ℝ)) =
      -fun i : Fin 3 => (m i : ℝ) := by
    funext i; simp
  rw [hm, fromCoord_neg, fromCoord_neg, neg_add, neg_neg]

/-- Division with remainder by the supercell size, coordinate by coordinate. -/
theorem exists_supercell_split {l : ℕ} (hl : 1 ≤ l) (n : Fin 3 → ℤ) :
    ∃ (j : Fin 3 → Fin l) (m : Fin 3 → ℤ),
      (fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i) = n := by
  have hl0 : (0 : ℤ) < l := by exact_mod_cast hl
  have h0 : ∀ i, 0 ≤ n i % (l : ℤ) := fun i => Int.emod_nonneg (n i) hl0.ne'
  refine ⟨fun i => ⟨(n i % (l : ℤ)).toNat, ?_⟩, fun i => -(n i / (l : ℤ)), funext fun i => ?_⟩
  · have h1 := Int.emod_lt_of_pos (n i) hl0
    have h2 := h0 i
    omega
  · have h3 := Int.emod_add_mul_ediv (n i) (l : ℤ)
    simp only [Int.toNat_of_nonneg (h0 i)]
    linarith

/-- A function on the lattice with at most one nonzero value, summed over the supercell
decomposition `n = j - l m`. -/
theorem sum_tsum_supercell_split {l : ℕ} (hl : 1 ≤ l) (f : (Fin 3 → ℤ) → ℝ)
    (n₀ : Fin 3 → ℤ) (hf : ∀ n, n ≠ n₀ → f n = 0) :
    ∑ j : Fin 3 → Fin l, ∑' m : Fin 3 → ℤ, f (fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i) =
      f n₀ := by
  obtain ⟨j₀, m₀, h₀⟩ := exists_supercell_split hl n₀
  have hinj := pc_split_injective l hl
  rw [Finset.sum_eq_single j₀]
  · rw [tsum_eq_single m₀, h₀]
    intro m hm
    refine hf _ fun h => hm ?_
    exact congrArg Prod.snd (hinj (h.trans h₀.symm : _ = _) : (j₀, m) = (j₀, m₀))
  · intro j _ hj
    have hz : ∀ m : Fin 3 → ℤ, f (fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i) = 0 := fun m =>
      hf _ fun h => hj (congrArg Prod.fst (hinj (h.trans h₀.symm : _ = _) : (j, m) = (j₀, m₀)))
    simp only [hz, tsum_zero]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

/-! ## The nuclei are distinct -/

/-- Two crystal nuclei at the same point belong to the same motif site: motif sites are
distinct modulo the lattice (`NeutralMotif.site_distinct`). -/
theorem crystalNucleus_site_eq (M : NeutralMotif Λ) {s s' : M.Site} {n n' : Fin 3 → ℤ}
    (h : crystalNucleus M ⟨s, n⟩ = crystalNucleus M ⟨s', n'⟩) : s = s' := by
  by_contra hne
  refine M.site_distinct hne ⟨fun i => n i - n' i, ?_⟩
  have hphys : M.site s' = M.site s + fromCoord Λ (fun i => ((n i - n' i : ℤ) : ℝ)) := by
    have hsub : fromCoord Λ (fun i => ((n i - n' i : ℤ) : ℝ)) =
        fromCoord Λ (fun i => (n i : ℝ)) - fromCoord Λ (fun i => (n' i : ℝ)) := by
      rw [← fromCoord_sub]
      congr 1
      funext i
      simp
    change M.site s + fromCoord Λ (fun i => (n i : ℝ)) =
      M.site s' + fromCoord Λ (fun i => (n' i : ℝ)) at h
    rw [hsub, ← add_sub_assoc, h, add_sub_cancel_right]
  exact congrArg WithLp.ofLp hphys

/-- Two crystal nuclei of one site at the same point have the same lattice index. -/
theorem crystalNucleus_shift_eq (M : NeutralMotif Λ) {s : M.Site} {n n' : Fin 3 → ℤ}
    (h : crystalNucleus M ⟨s, n⟩ = crystalNucleus M ⟨s, n'⟩) : n = n' := by
  change M.site s + fromCoord Λ (fun i => (n i : ℝ)) =
    M.site s + fromCoord Λ (fun i => (n' i : ℝ)) at h
  have hc := fromCoord_injective' Λ (add_left_cancel h)
  funext i
  exact_mod_cast congrFun hc i

/-! ## The charge at the center -/

/-- At a nuclear centre the centre charge is the charge of that nucleus. -/
theorem centreCharge_eq_charge (M : NeutralMotif Λ) {c : Phys} {s : M.Site} {n : Fin 3 → ℤ}
    (h : crystalNucleus M ⟨s, n⟩ = c) : centreCharge M c = M.charge s := by
  classical
  let _ := M.fintypeSite
  unfold centreCharge
  rw [Finset.sum_eq_single s, ite_eq_left ⟨n, h⟩]
  · intro s' _ hne
    rw [ite_eq_right]
    rintro ⟨n', h'⟩
    exact hne (crystalNucleus_site_eq M (h'.trans h.symm))
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The centre charge at a crystal nucleus. -/
theorem centreCharge_crystalNucleus (M : NeutralMotif Λ) (p : (_ : M.Site) × (Fin 3 → ℤ)) :
    centreCharge M (crystalNucleus M p) = M.charge p.1 :=
  centreCharge_eq_charge M (s := p.1) (n := p.2) rfl

/-- At an interstitial centre the centre charge is `0`. -/
theorem centreCharge_eq_zero (M : NeutralMotif Λ) {c : Phys}
    (h : ∀ p, crystalNucleus M p ≠ c) : centreCharge M c = 0 := by
  classical
  let _ := M.fintypeSite
  unfold centreCharge
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [ite_eq_right]
  rintro ⟨n, hn⟩
  exact h ⟨s, n⟩ hn

/-- The centre is a nucleus, with its charge, or interstitial, with charge `0`. -/
theorem centreCharge_cases (M : NeutralMotif Λ) (c : Phys) :
    (∃ p, crystalNucleus M p = c ∧ centreCharge M c = M.charge p.1) ∨
      ((∀ p, crystalNucleus M p ≠ c) ∧ centreCharge M c = 0) := by
  by_cases h : ∃ p, crystalNucleus M p = c
  · obtain ⟨p, hp⟩ := h
    exact Or.inl ⟨p, hp, centreCharge_eq_charge M (s := p.1) (n := p.2) hp⟩
  · have h' : ∀ p, crystalNucleus M p ≠ c := fun p hp => h ⟨p, hp⟩
    exact Or.inr ⟨h', centreCharge_eq_zero M h'⟩

/-! ## Separation -/

/-- Separation holds with every smaller distance. -/
theorem ChartSeparated.mono {M : NeutralMotif Λ} {c : Phys} {a a' : ℝ}
    (h : ChartSeparated M c a) (ha : a' ≤ a) : ChartSeparated M c a' :=
  fun p => (h p).imp_right ha.trans

/-- Every physical centre is separated at some positive scale. -/
theorem exists_chartSeparated (M : NeutralMotif Λ) (c : Phys) :
    ∃ a > (0 : ℝ), ChartSeparated M c a :=
  exists_crystalNucleus_clearance M c

/-- A nucleus other than the centre is at distance at least `a - ‖x‖` from the point `c + x`. -/
theorem ChartSeparated.sub_norm_le {M : NeutralMotif Λ} {c : Phys} {a : ℝ}
    (h : ChartSeparated M c a) {p : (_ : M.Site) × (Fin 3 → ℤ)} (hp : crystalNucleus M p ≠ c)
    (x : Phys) : a - ‖x‖ ≤ ‖c + x - crystalNucleus M p‖ := by
  have h1 : a ≤ ‖c - crystalNucleus M p‖ := (h p).resolve_left hp
  have h2 : ‖c - crystalNucleus M p‖ ≤ ‖c + x - crystalNucleus M p‖ + ‖x‖ := by
    have he : c - crystalNucleus M p = (c + x - crystalNucleus M p) - x := by abel
    rw [he]
    exact norm_sub_le _ _
  linarith

/-- A kernel supported in the ball of radius `b` vanishes at the displacement from a nucleus
other than the centre to the point `c + x`, when `‖x‖ + b ≤ a`. -/
theorem ChartSeparated.kernel_eq_zero {M : NeutralMotif Λ} {c : Phys} {a b : ℝ}
    (h : ChartSeparated M c a) {K : Phys → ℝ} (hK : ∀ w, b ≤ ‖w‖ → K w = 0) {x : Phys}
    (hx : ‖x‖ + b ≤ a) {p : (_ : M.Site) × (Fin 3 → ℤ)} (hp : crystalNucleus M p ≠ c) :
    K (c + x - crystalNucleus M p) = 0 :=
  hK _ (by linarith [h.sub_norm_le hp x])

/-- A point `c + x` with `0 < ‖x‖ < a` about a separated centre is not a nucleus. -/
theorem ChartSeparated.crystalNucleus_ne {M : NeutralMotif Λ} {c : Phys} {a : ℝ}
    (h : ChartSeparated M c a) {x : Phys} (hx0 : x ≠ 0) (hxa : ‖x‖ < a)
    (p : (_ : M.Site) × (Fin 3 → ℤ)) : crystalNucleus M p ≠ c + x := by
  intro hp
  rcases h p with h1 | h1
  · exact hx0 (by simpa using hp.symm.trans h1)
  · rw [hp] at h1
    simp only [sub_add_cancel_left, norm_neg] at h1
    linarith

/-! ## The nuclei of the supercell -/

section Supercell

variable (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)

/-- **Lattice images of a supercell nucleus.** The periodized kernel at tag minus nucleus is the
sum of the kernel over the displacements from the crystal nuclei `crystalNucleus M ⟨s, j - l m⟩`
to the point `y`. -/
theorem greenPeriodize_sub_nucleusCell (K : Phys → ℝ) (y : Phys) (j : Fin 3 → Fin l)
    (s : M.Site) :
    greenPeriodize (Λ.supercell l hl) K
        (greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s) =
      ∑' m : Fin 3 → ℤ,
        K (y - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩) := by
  have hθ : greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s =
      toCell (toCoord (Λ.supercell l hl) (y - M.nuclearPosition l j s)) :=
    greenProjection_sub' (Λ.supercell l hl) y (M.nuclearPosition l j s)
  rw [hθ, greenPeriodize_toCell', fromCoord_toCoord]
  refine tsum_congr fun m => ?_
  rw [← nuclearPosition_sub_fromCoord M l hl j s m]
  congr 1
  abel

/-- The tag point `greenProjection S y` is the supercell nucleus `(j, s)` exactly when `y` is one
of its lattice images. -/
theorem greenProjection_sub_nucleusCell_eq_zero_iff (y : Phys) (j : Fin 3 → Fin l)
    (s : M.Site) :
    greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s = 0 ↔
      ∃ m : Fin 3 → ℤ,
        crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩ = y := by
  have hθ : greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s =
      greenProjection (Λ.supercell l hl) (y - M.nuclearPosition l j s) :=
    greenProjection_sub' (Λ.supercell l hl) y (M.nuclearPosition l j s)
  rw [hθ, greenProjection_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    rw [greenLatticeVector] at hn
    rw [← nuclearPosition_sub_fromCoord M l hl j s (-n), fromCoord_intCast_neg, hn]
    abel
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [← nuclearPosition_sub_fromCoord M l hl j s m] at hm
    rw [greenLatticeVector, fromCoord_intCast_neg, ← hm]
    abel

/-- A physical point that is not a crystal nucleus does not project to a supercell nucleus. -/
theorem greenProjection_sub_nucleusCell_ne_zero {y : Phys} (hy : ∀ p, crystalNucleus M p ≠ y)
    (j : Fin 3 → Fin l) (s : M.Site) :
    greenProjection (Λ.supercell l hl) y - nucleusCell M l hl j s ≠ 0 := fun h => by
  obtain ⟨m, hm⟩ := (greenProjection_sub_nucleusCell_eq_zero_iff M l hl y j s).mp h
  exact hy _ hm

/-- The same, written as an inequality of points of the torus. -/
theorem nucleusCell_ne_greenProjection {y : Phys} (hy : ∀ p, crystalNucleus M p ≠ y)
    (j : Fin 3 → Fin l) (s : M.Site) :
    nucleusCell M l hl j s ≠ greenProjection (Λ.supercell l hl) y := fun h =>
  greenProjection_sub_nucleusCell_ne_zero M l hl hy j s (sub_eq_zero.mpr h.symm)

end Supercell

/-! ## The charge at the center as a sum over the supercell -/

/-- One site summed over the supercell cells: the copy of the site in cell `j` sits at the reduced
centre `greenProjection S c` for exactly one `j` if the site has a lattice image at `c`, and for
no `j` otherwise. -/
private theorem sum_ite_nucleusCell_eq (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c : Phys)
    (s : M.Site) [Decidable (∃ n : Fin 3 → ℤ, crystalNucleus M ⟨s, n⟩ = c)] :
    (∑ j : Fin 3 → Fin l,
        if nucleusCell M l hl j s = greenProjection (Λ.supercell l hl) c then M.charge s else 0) =
      if ∃ n : Fin 3 → ℤ, crystalNucleus M ⟨s, n⟩ = c then M.charge s else 0 := by
  have key : ∀ j : Fin 3 → Fin l,
      nucleusCell M l hl j s = greenProjection (Λ.supercell l hl) c ↔
        ∃ m : Fin 3 → ℤ, crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩ = c :=
    fun j => by
      rw [← greenProjection_sub_nucleusCell_eq_zero_iff M l hl c j s, sub_eq_zero, eq_comm]
  split_ifs with hs
  · obtain ⟨n₀, hn₀⟩ := hs
    obtain ⟨j₀, m₀, h₀⟩ := exists_supercell_split hl n₀
    rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left ((key j₀).mpr ⟨m₀, by rw [h₀]; exact hn₀⟩)
    · intro j _ hj
      rw [ite_eq_right]
      intro hjc
      obtain ⟨m, hm⟩ := (key j).mp hjc
      have hn : (fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i) = n₀ :=
        crystalNucleus_shift_eq M (hm.trans hn₀.symm)
      exact hj (congrArg Prod.fst
        (pc_split_injective l hl (hn.trans h₀.symm : _ = _) : (j, m) = (j₀, m₀)))
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · refine Finset.sum_eq_zero fun j _ => ite_eq_right fun hjc => ?_
    obtain ⟨m, hm⟩ := (key j).mp hjc
    exact hs ⟨_, hm⟩

/-- The charge at `c` is the sum of the charges of the nuclei of the supercell that sit at the image
of `c` in the torus. -/
theorem centreCharge_eq_siteCharge (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (c : Phys) :
    centreCharge M c = (letI := M.fintypeSite;
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        if nucleusCell M l hl j s = greenProjection (Λ.supercell l hl) c then M.charge s else 0) := by
  classical
  unfold centreCharge
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => (sum_ite_nucleusCell_eq M l hl c s).symm

/-! ## A kernel of short range -/

section Supercell

variable (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)

/-- The sum over the supercell cells of the periodized kernel at tag minus the nuclei of one
site: `K x` if the site has a lattice image at the centre, `0` otherwise. -/
theorem sum_greenPeriodize_sub_nucleusCell_site {c : Phys} {a b : ℝ}
    (hsep : ChartSeparated M c a) {K : Phys → ℝ} (hK : ∀ w, b ≤ ‖w‖ → K w = 0) {x : Phys}
    (hx : ‖x‖ + b ≤ a) (s : M.Site) [Decidable (∃ n : Fin 3 → ℤ, crystalNucleus M ⟨s, n⟩ = c)] :
    ∑ j : Fin 3 → Fin l, greenPeriodize (Λ.supercell l hl) K
        (greenProjection (Λ.supercell l hl) (c + x) - nucleusCell M l hl j s) =
      if ∃ n : Fin 3 → ℤ, crystalNucleus M ⟨s, n⟩ = c then K x else 0 := by
  simp only [greenPeriodize_sub_nucleusCell]
  split_ifs with hs
  · obtain ⟨n₀, hn₀⟩ := hs
    rw [sum_tsum_supercell_split hl (fun n => K (c + x - crystalNucleus M ⟨s, n⟩)) n₀, hn₀,
      add_sub_cancel_left]
    intro n hn
    refine hsep.kernel_eq_zero hK hx fun h => hn ?_
    exact crystalNucleus_shift_eq M (h.trans hn₀.symm)
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hz : ∀ m : Fin 3 → ℤ, K (c + x -
        crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l : ℤ) * m i⟩) = 0 := fun m =>
      hsep.kernel_eq_zero hK hx fun h => hs ⟨_, h⟩
    simp only [hz, tsum_zero]

/-- **The nuclear periodized sum collapses to the centre.** For a kernel `K` that vanishes
outside the ball of radius `b`, a separated centre `c` and a tag point `c + x` with
`‖x‖ + b ≤ a`, the charge-weighted sum of the periodized kernel at tag minus nucleus over all
supercell nuclei is `centreCharge M c * K x`: every lattice image of a nucleus other than the
centre is at distance at least `a - ‖x‖ ≥ b` from the tag point. -/
theorem nuclear_greenPeriodize_eq_centreCharge {c : Phys} {a b : ℝ}
    (hsep : ChartSeparated M c a) {K : Phys → ℝ} (hK : ∀ w, b ≤ ‖w‖ → K w = 0) {x : Phys}
    (hx : ‖x‖ + b ≤ a) :
    letI := M.fintypeSite
    ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        greenPeriodize (Λ.supercell l hl) K
          (greenProjection (Λ.supercell l hl) (c + x) - nucleusCell M l hl j s) =
      centreCharge M c * K x := by
  classical
  let _ := M.fintypeSite
  unfold centreCharge
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, sum_greenPeriodize_sub_nucleusCell_site M l hl hsep hK hx s]
  split_ifs <;> simp

end Supercell

/-! ## The potential of the tag for simple kernels -/

/-- The total nuclear charge of the supercell is the number of spectators plus one. -/
theorem nuclear_charge_total_eq_spectators_add_one (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) :
    letI := M.fintypeSite
    (∑ _j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s) = (spectators M l : ℝ) + 1 := by
  rw [nuclear_charge_total M l, particles_succ M hl]
  push_cast
  rfl

/-- The number of spectators minus the total nuclear charge is `-1`. -/
theorem spectators_sub_nuclear_charge_total (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l) :
    letI := M.fintypeSite
    (spectators M l : ℝ) - ∑ _j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s = -1 := by
  rw [nuclear_charge_total_eq_spectators_add_one M hl]
  ring

section TagPotential

variable (M : NeutralMotif Λ) {l : ℕ} (hl : 1 ≤ l)

/-- The tag potential depends on the kernel only through its values at the tag–spectator and
tag–nucleus differences. -/
theorem tagPotential_congr {G H : Cell → ℝ} {z : Cell}
    {q : Fin (spectators M l) → Cell × Fin 2}
    (hs : ∀ k, G ((q k).1 - z) = H ((q k).1 - z))
    (hn : ∀ j s, G (z - nucleusCell M l hl j s) = H (z - nucleusCell M l hl j s)) :
    tagPotential M l hl G z q = tagPotential M l hl H z q := by
  unfold tagPotential
  simp only [hs, hn]

theorem tagPotential_add (G H : Cell → ℝ) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    tagPotential M l hl (fun θ => G θ + H θ) z q =
      tagPotential M l hl G z q + tagPotential M l hl H z q := by
  unfold tagPotential
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem tagPotential_sub (G H : Cell → ℝ) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    tagPotential M l hl (fun θ => G θ - H θ) z q =
      tagPotential M l hl G z q - tagPotential M l hl H z q := by
  unfold tagPotential
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The tag potential of a constant kernel `κ` is `-κ`: there are `N - 1` spectators and the
total nuclear charge is `N`. -/
theorem tagPotential_const (κ : ℝ) (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2) :
    tagPotential M l hl (fun _ => κ) z q = -κ := by
  have h := spectators_sub_nuclear_charge_total M hl
  have hk : (∑ _k : Fin (spectators M l), κ) = (spectators M l : ℝ) * κ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold tagPotential
  simp only [← Finset.sum_mul]
  rw [hk]
  linear_combination κ * h

/-- **The tag potential of a periodized short kernel.** For a kernel `K` that vanishes outside
the ball of radius `b`, a separated centre `c` and the tag point `c + x` with `‖x‖ + b ≤ a`,
only the nucleus at the centre remains in the nuclear part. -/
theorem tagPotential_greenPeriodize {c : Phys} {a b : ℝ} (hsep : ChartSeparated M c a)
    {K : Phys → ℝ} (hK : ∀ w, b ≤ ‖w‖ → K w = 0) {x : Phys} (hx : ‖x‖ + b ≤ a)
    (q : Fin (spectators M l) → Cell × Fin 2) :
    tagPotential M l hl (greenPeriodize (Λ.supercell l hl) K)
        (greenProjection (Λ.supercell l hl) (c + x)) q =
      (∑ k, greenPeriodize (Λ.supercell l hl) K
          ((q k).1 - greenProjection (Λ.supercell l hl) (c + x))) -
        centreCharge M c * K x := by
  unfold tagPotential
  rw [nuclear_greenPeriodize_eq_centreCharge M l hl hsep hK hx]

end TagPotential

end ThermalCrystals.Ground
