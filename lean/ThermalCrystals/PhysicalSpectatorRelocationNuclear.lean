import ThermalCrystals.PhysicalSpectatorRelocationNear

/-! # The nuclear pieces of the collar relocation cost

The nuclei of the supercell lying in the near window are, for every large
supercell, exactly the lattice translates `site a + A n` in the physical ball of
radius `7R/2`: a fixed finite list independent of the supercell
(`near_nuclei_enum`). The bare poles `v_K` of this list cancel the nuclear
singularities at the inserted position. What remains is the bounded Green
remainder, and the damping absorbs the insertion count (`bounded_piece_pointwise`).
This proves `CollarNuclearInsertCost` with no further input.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator AdjointCoulomb

private abbrev Tag := Cell × Fin 2

/-! ## Lattice bookkeeping -/

theorem unitCircle_coe_eq_iff (x y : ℝ) :
    ((x : UnitAddCircle) = (y : UnitAddCircle)) ↔ ∃ m : ℤ, x - y = m := by
  change (QuotientAddGroup.mk x : ℝ ⧸ AddSubgroup.zmultiples (1:ℝ)) = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨-m, by simp at hm; push_cast; linarith⟩
  · rintro ⟨m, hm⟩; exact ⟨-m, by simp; linarith⟩

theorem fromCoord_add_reloc (Λ : Lattice) (u v : Fin 3 → ℝ) :
    fromCoord Λ (u + v) = fromCoord Λ u + fromCoord Λ v := by
  simp only [fromCoord, Matrix.mulVec_add, WithLp.toLp_add]

/-- The physical position of a lattice translate of a motif site. -/
def relocLatticeSite {Λ : Lattice} (M : NeutralMotif Λ) (p : M.Site × (Fin 3 → ℤ)) : Phys :=
  M.site p.1 + fromCoord Λ (fun k => (p.2 k : ℝ))

/-- Reduction of an integer translation modulo the supercell. -/
def relocReduce (l : ℕ) (hl : 1 ≤ l) (n : Fin 3 → ℤ) : Fin 3 → Fin l := fun k =>
  ⟨(n k % (l:ℤ)).toNat, by
    have h1 := Int.emod_lt_of_pos (n k) (show (0:ℤ) < l by omega)
    have h2 := Int.emod_nonneg (n k) (show (l:ℤ) ≠ 0 by omega)
    omega⟩

theorem relocReduce_val (l : ℕ) (hl : 1 ≤ l) (n : Fin 3 → ℤ) (k : Fin 3) :
    (((relocReduce l hl n k : ℕ) : ℤ)) = n k % (l:ℤ) := by
  simp only [relocReduce]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (show (l:ℤ) ≠ 0 by omega))

theorem nuclearPosition_eq_reloc {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (j : Fin 3 → Fin l)
    (a : M.Site) : M.nuclearPosition l j a = M.site a + fromCoord Λ (fun k => ((j k : ℕ) : ℝ)) := by
  ext i
  rfl

/-- The nucleus `(n mod l, a)` is the projection of the lattice translate `site a + A n`. -/
theorem relocNucleus_reduce {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (p : M.Site × (Fin 3 → ℤ)) :
    relocNucleus M l hl (relocReduce l hl p.2) p.1 =
      greenProjection (Λ.supercell l hl) (relocLatticeSite M p) := by
  have hl0 : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
  funext k
  change ((toCoord (Λ.supercell l hl) (M.nuclearPosition l (relocReduce l hl p.2) p.1) k : ℝ) :
    UnitAddCircle) = ((toCoord (Λ.supercell l hl) (relocLatticeSite M p) k : ℝ) : UnitAddCircle)
  rw [unitCircle_coe_eq_iff, toCoord_supercell_eq, toCoord_supercell_eq, nuclearPosition_eq_reloc,
    relocLatticeSite, pair_toCoord_add, pair_toCoord_add, toCoord_fromCoord, toCoord_fromCoord]
  refine ⟨-(p.2 k / (l:ℤ)), ?_⟩
  have hv := relocReduce_val l hl p.2 k
  have hdiv := Int.mul_ediv_add_emod (p.2 k) (l:ℤ)
  have hv' : (((relocReduce l hl p.2 k : ℕ) : ℝ)) = ((p.2 k % (l:ℤ) : ℤ) : ℝ) := by
    rw [← hv]; norm_cast
  simp only [Pi.add_apply]
  rw [hv']
  field_simp
  have : ((p.2 k : ℤ) : ℝ) = ((p.2 k % (l:ℤ) : ℤ) : ℝ) + (l:ℝ) * ((p.2 k / (l:ℤ) : ℤ) : ℝ) := by
    have h' : ((l:ℤ) * (p.2 k / (l:ℤ)) + p.2 k % (l:ℤ) : ℤ) = p.2 k := hdiv
    have h'' : (((l:ℤ) * (p.2 k / (l:ℤ)) + p.2 k % (l:ℤ) : ℤ) : ℝ) = ((p.2 k : ℤ) : ℝ) := by rw [h']
    push_cast at h''
    linarith
  push_cast at this ⊢
  linarith

/-- Integer translates of a site in a fixed ball have bounded coordinates. -/
theorem relocLatticeSite_coord_le {Λ : Lattice} (M : NeutralMotif Λ) (p : M.Site × (Fin 3 → ℤ))
    {r : ℝ} (hp : ‖relocLatticeSite M p‖ ≤ r) (k : Fin 3) :
    |(p.2 k : ℝ)| ≤ invCoordLip Λ * (r + ‖M.site p.1‖) := by
  have h := abs_toCoord_sub_le Λ (relocLatticeSite M p) (M.site p.1) k
  rw [relocLatticeSite, pair_toCoord_add, toCoord_fromCoord] at h
  simp only [Pi.add_apply, add_sub_cancel_left] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (invCoordLip_nonneg Λ))
  rw [dist_eq_norm]
  calc ‖M.site p.1 + fromCoord Λ (fun k => (p.2 k : ℝ)) - M.site p.1‖
      ≤ ‖M.site p.1 + fromCoord Λ (fun k => (p.2 k : ℝ))‖ + ‖M.site p.1‖ := norm_sub_le _ _
    _ ≤ r + ‖M.site p.1‖ := by
        have : ‖M.site p.1 + fromCoord Λ (fun k => (p.2 k : ℝ))‖ ≤ r := hp
        linarith

/-- **The nuclei of the near window.** A fixed finite list of lattice translates,
chosen from `R` only, enumerates the supercell nuclei in the near window for all
large supercells. -/
theorem near_nuclei_enum {Λ : Lattice} (M : NeutralMotif Λ) {R : ℝ} (hR : 0 < R) :
    ∃ L : Finset (M.Site × (Fin 3 → ℤ)), (∀ p ∈ L, ‖relocLatticeSite M p‖ ≤ 7/2*R) ∧
      ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l) (G : Cell → ℝ) (θ : Cell),
        relocWindowNuclear M l hl G (collarNearWindow (Λ.supercell l hl) R) θ =
          ∑ p ∈ L, M.charge p.1 * G (θ - greenProjection (Λ.supercell l hl) (relocLatticeSite M p)) := by
  classical
  letI := M.fintypeSite
  let smax := ∑ a : M.Site, ‖M.site a‖
  have hsmax (a : M.Site) : ‖M.site a‖ ≤ smax :=
    Finset.single_le_sum (f := fun a => ‖M.site a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  let N0 : ℕ := ⌈invCoordLip Λ * (7/2*R + smax)⌉₊
  let box : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N0:ℤ)) N0)
  let L := (Finset.univ ×ˢ box).filter (fun p : M.Site × (Fin 3 → ℤ) => ‖relocLatticeSite M p‖ ≤ 7/2*R)
  have hbox (p : M.Site × (Fin 3 → ℤ)) (hp : ‖relocLatticeSite M p‖ ≤ 7/2*R) : p.2 ∈ box := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro k
    have h1 := relocLatticeSite_coord_le M p hp k
    have h2 : invCoordLip Λ * (7/2*R + ‖M.site p.1‖) ≤ N0 :=
      (mul_le_mul_of_nonneg_left (by linarith [hsmax p.1]) (invCoordLip_nonneg Λ)).trans (Nat.le_ceil _)
    have h3 := abs_le.mp (h1.trans h2)
    constructor
    · have : (-(N0:ℝ)) ≤ (p.2 k : ℝ) := h3.1
      exact_mod_cast this
    · have : (p.2 k : ℝ) ≤ (N0:ℝ) := h3.2
      exact_mod_cast this
  have hL (p : M.Site × (Fin 3 → ℤ)) : p ∈ L ↔ ‖relocLatticeSite M p‖ ≤ 7/2*R := by
    simp only [L, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hbox p h, h⟩⟩
  refine ⟨L, fun p hp => (hL p).mp hp, ?_⟩
  filter_upwards [eventually_chart_fits Λ (R := R), eventually_gt_atTop (2*N0)] with l fitl hlN
  intro hl G θ
  let S := Λ.supercell l hl
  have fit := fitl hl
  obtain ⟨-, -, left, -⟩ := chartSection_spec S (by positivity : (0:ℝ) ≤ 4*R) fit
  let U := collarNearWindow S R
  -- the left side as a filtered sum over nuclei
  have hlhs : relocWindowNuclear M l hl G U θ =
      ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : (Fin 3 → Fin l) × M.Site =>
        relocNucleus M l hl q.1 q.2 ∈ U), M.charge q.2 * G (θ - relocNucleus M l hl q.1 q.2) := by
    unfold relocWindowNuclear
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun a _ => ?_))
    by_cases h : relocNucleus M l hl j a ∈ U
    · rw [Set.indicator_of_mem h, if_pos h]
    · rw [Set.indicator_of_notMem h, if_neg h]
  rw [hlhs]
  symm
  refine Finset.sum_bij (fun p _ => (relocReduce l hl p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    rw [relocNucleus_reduce]
    exact ⟨relocLatticeSite M p, mem_closedBall_zero_iff.mpr ((hL p).mp hp), rfl⟩
  · intro p hp p' hp' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have b1 := hbox p ((hL p).mp hp)
    have b2 := hbox p' ((hL p').mp hp')
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at b1 b2
    refine Prod.ext h2 (funext fun k => ?_)
    have hk := congrArg (fun f => ((f k : ℕ) : ℤ)) h1
    simp only [relocReduce_val] at hk
    have hd : (l:ℤ) ∣ p.2 k - p'.2 k := Int.ModEq.dvd hk.symm
    have hlt : |p.2 k - p'.2 k| < (l:ℤ) := by
      have := b1 k; have := b2 k
      rw [abs_lt]; constructor <;> push_cast <;> omega
    have := Int.eq_zero_of_abs_lt_dvd hd hlt
    omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    obtain ⟨Z, hZ, hZeq⟩ := hq
    obtain ⟨j, a⟩ := q
    have hl0 : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have hcoord : ∀ k, ∃ m : ℤ, toCoord S Z k - toCoord S (M.nuclearPosition l j a) k = m := by
      intro k
      have := congrFun hZeq k
      exact (unitCircle_coe_eq_iff _ _).mp this
    choose m hm using hcoord
    let n : Fin 3 → ℤ := fun k => ((j k : ℕ) : ℤ) + (l:ℤ) * m k
    have hZn : Z = relocLatticeSite M (a, n) := by
      have hc : toCoord Λ Z = toCoord Λ (M.site a) + fun k => ((n k : ℤ) : ℝ) := by
        funext k
        have h1 := hm k
        rw [toCoord_supercell_eq, toCoord_supercell_eq, nuclearPosition_eq_reloc, pair_toCoord_add,
          toCoord_fromCoord] at h1
        simp only [Pi.add_apply] at h1
        field_simp at h1
        simp only [Pi.add_apply, n]
        push_cast
        linarith
      rw [relocLatticeSite, ← fromCoord_toCoord Λ Z, hc, fromCoord_add_reloc, fromCoord_toCoord]
    have hnorm : ‖relocLatticeSite M (a, n)‖ ≤ 7/2*R := by
      rw [← hZn]; exact mem_closedBall_zero_iff.mp hZ
    refine ⟨(a, n), (hL _).mpr hnorm, ?_⟩
    simp only [Prod.mk.injEq, and_true]
    funext k
    apply Fin.ext
    have hv := relocReduce_val l hl n k
    have hj : (((j k : ℕ) : ℤ)) % (l:ℤ) = ((j k : ℕ) : ℤ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (j k).isLt)
    have : n k % (l:ℤ) = ((j k : ℕ) : ℤ) := by
      simp only [n]; rw [Int.add_mul_emod_self_left, hj]
    rw [this] at hv
    exact_mod_cast hv
  · intro p hp
    rw [relocNucleus_reduce]

/-! ## Pieces bounded on the donor ball -/

/-- **A piece bounded on the donor ball costs at most a constant.** The damping
on the probe ball absorbs the insertion count and the number of donors. -/
theorem bounded_piece_pointwise {N : ℕ} (P : (n : ℕ) → Tag → Tag → SectorConfig n → ℝ)
    (E K : Set Cell) (hEK : E ⊆ K) (c : Cell → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hcK : ∀ θ ∈ K, δ ≤ c θ ^ 4) {ε : ℝ} (hε : 0 < ε) (x₀ : Tag) {A : ℝ} (hA : 0 ≤ A)
    (hP : ∀ n t (y : SectorConfig n), t.1 ∈ E → |P n x₀ t y| ≤ A) (q : SectorConfig N) :
    relocPieceCostAll P E K ε c x₀ q ≤
      ENNReal.ofReal (A^2 * (24 * Real.exp (2*ε*δ) / (2*ε*δ)^4)) := by
  cases N with
  | zero => change (0:ℝ≥0∞) ≤ _; positivity
  | succ n =>
  set a := 2*ε*δ with ha_def
  have ha : 0 < a := by positivity
  let ind (i : Fin (n+1)) : ℝ := K.indicator (fun _ => (1:ℝ)) (q i).1
  set MK := ∑ j, ind j with hMK
  have hMK0 : 0 ≤ MK := Finset.sum_nonneg (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  let val : ℝ := MK * Real.exp (-(a*(MK-1))) * A^2
  have term (i : Fin (n+1)) :
      relocPieceTerm (P n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) ≤ ENNReal.ofReal (ind i * val) := by
    unfold relocPieceTerm cellWeight
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    by_cases hE : (q i).1 ∈ E
    swap
    · simp [hE]
    have hK : (q i).1 ∈ K := hEK hE
    have hi : ind i = 1 := by simp [ind, hK]
    simp only [Set.indicator_of_mem hE, one_mul, hi]
    rw [tagCount_eq_sum]
    simp only [Function.comp_apply]
    rw [sum_swap_tail q i (fun t => K.indicator (fun _ => (1:ℝ)) t.1),
      sum_swap_tail q i (fun t => c t.1 ^ 4)]
    set tc := ∑ j ∈ Finset.univ.erase i, K.indicator (fun _ => (1:ℝ)) (q j).1
    set S4 := ∑ j ∈ Finset.univ.erase i, c (q j).1 ^ 4
    have htc : MK = 1 + tc := by
      rw [hMK, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ind, hi]
      rfl
    have hS4 : δ * tc ≤ S4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => by
        by_cases hj : (q j).1 ∈ K
        · simp [hj, hcK _ hj]
        · simp [hj]; positivity)
    have hW : Real.exp (-ε * S4) ^ 2 ≤ Real.exp (-(a*(MK-1))) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [htc, ha_def]; push_cast; nlinarith
    have hPA : (P n x₀ (q i) ((q ∘ Equiv.swap 0 i) ∘ Fin.succ))^2 ≤ A^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hP n (q i) _ hE) 2
    have hfin : (1 + tc) * Real.exp (-ε * S4) ^ 2 * (P n x₀ (q i) ((q ∘ Equiv.swap 0 i) ∘ Fin.succ))^2 ≤
        MK * Real.exp (-(a*(MK-1))) * A^2 := by
      have h1 : 0 ≤ 1 + tc := by rw [← htc]; exact hMK0
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hW h1) hPA (sq_nonneg _)
        (mul_nonneg h1 (Real.exp_pos _).le)
      calc _ ≤ (1 + tc) * Real.exp (-(a*(MK-1))) * A^2 := h2
        _ = MK * Real.exp (-(a*(MK-1))) * A^2 := by rw [← htc]
    exact ENNReal.ofReal_le_ofReal hfin
  unfold relocPieceCostAll relocPieceCost
  calc _ ≤ ∑ i, ENNReal.ofReal (ind i * val) := Finset.sum_le_sum (fun i _ => term i)
    _ = ENNReal.ofReal (MK * val) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)), ← Finset.sum_mul]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hMKnat : MK = (tagCount K q : ℝ) := (tagCount_eq_sum K q).symm
        by_cases hM : tagCount K q = 0
        · have : MK = 0 := by rw [hMKnat, hM]; simp
          rw [this, zero_mul]; positivity
        · have hM1 : 1 ≤ MK := by
            rw [hMKnat]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM
          have hb := pow_four_exp_le ha MK hMK0
          have hM4 : MK * MK ≤ MK^4 := by
            have h1 : 1 ≤ MK * MK := by nlinarith
            calc MK * MK = MK * MK * 1 := by ring
              _ ≤ MK * MK * (MK * MK) := by gcongr
              _ = MK^4 := by ring
          calc MK * val = MK * MK * Real.exp (-(a*(MK-1))) * A^2 := by ring
            _ ≤ MK^4 * Real.exp (-(a*(MK-1))) * A^2 := by gcongr
            _ ≤ (24 * Real.exp a / a^4) * A^2 := by gcongr
            _ = _ := by ring

/-! ## The insertion piece -/

/-- **The nuclear insertion piece is bounded.** The nuclei of the near window,
seen from the inserted position, are cancelled by the bare Coulomb poles of the
finitely many nuclei in the window, up to the bounded regular part of the
periodic Green function. -/
theorem collarNuclearInsertCost_proved {Λ : Lattice} (M : NeutralMotif Λ) (β : ℝ) :
    CollarNuclearInsertCost Λ M β := by
  classical
  intro R hR ε hε
  obtain ⟨L, hLn, henum⟩ := near_nuclei_enum M hR
  obtain ⟨δc, hδc, hplat⟩ := collarBump_window_pos hR
  set δ := δc^4 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨Cg, hCg, egreen⟩ := green_window_rep Λ (ρ := 7*R) (by positivity)
  let m := L.card
  let e : Fin m ≃ L := L.equivFin.symm
  let a : Fin m → ℝ := fun i => -M.charge (e i).1.1
  let Rn : Fin m → Phys := fun i => relocLatticeSite M (e i).1
  set Acon := Cg * ∑ p ∈ L, |M.charge p.1| with hAcon
  have hAc : 0 ≤ Acon := mul_nonneg hCg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set Kd := 24 * Real.exp (2*ε*δ) / (2*ε*δ)^4 with hKd
  have hKd0 : 0 ≤ Kd := by positivity
  refine ⟨m, a, Rn, Acon * Real.sqrt Kd, by positivity, ?_⟩
  filter_upwards [egreen, eventually_chart_fits Λ (R := R), henum] with l hgl fitl hen
  intro hl B
  have fit := fitl hl
  let S := Λ.supercell l hl
  obtain ⟨g, hgB, hgb⟩ := hgl hl B.green_eq
  have hgG : evenGreen B.green_eq =ᵐ[μcell] g := (evenGreen_ae B.green_eq).trans hgB.symm
  have hae : ∀ᵐ x₀ ∂spaceSpinMeasure S, ∀ p : L,
      evenGreen B.green_eq (x₀.1 - greenProjection S (relocLatticeSite M p.1)) =
        g (x₀.1 - greenProjection S (relocLatticeSite M p.1)) := by
    rw [ae_all_iff]
    intro p
    exact (reloc_shift_qmp S _).ae_eq_comp hgG
  filter_upwards [hae] with x₀ hx hx₀
  obtain ⟨X₀, hX₀, hX₀eq⟩ := hx₀
  have hX₀n : ‖X₀‖ < 3*R := mem_ball_zero_iff.mp hX₀
  have hsec : chartSection S (4*R) x₀.1 = X₀ := by
    rw [← hX₀eq]
    exact (chartSection_spec S (by positivity) fit).2.2.1 X₀
      (mem_closedBall_zero_iff.mpr (by linarith))
  obtain ⟨cb, cval, -⟩ := collarField_spec S (mul_pos two_pos hR) (by linarith)
  have hcK : ∀ θ ∈ greenProjection S '' closedBall 0 (3*R),
      δ ≤ collarField S (mul_pos two_pos hR) θ ^ 4 := by
    rintro θ ⟨y, hy, rfl⟩
    have h1 : δc ≤ collarField S (mul_pos two_pos hR) (greenProjection S y) :=
      (hplat y (closedBall_subset_closedBall (by linarith) hy)).trans_eq
        (cval y (closedBall_subset_closedBall (by linarith) hy)).symm
    exact pow_le_pow_left₀ hδc.le h1 4
  have hsum : ∑ i, a i / ‖X₀ - Rn i‖ =
      ∑ p ∈ L, -(M.charge p.1 * ‖X₀ - relocLatticeSite M p‖⁻¹) := by
    rw [← Finset.sum_coe_sort L]
    exact Fintype.sum_equiv e _ _ (fun i => by simp only [a, Rn, div_eq_mul_inv, neg_mul])
  have hterm (p : M.Site × (Fin 3 → ℤ)) (hp : p ∈ L) :
      |evenGreen B.green_eq (x₀.1 - greenProjection S (relocLatticeSite M p)) -
        ‖X₀ - relocLatticeSite M p‖⁻¹| ≤ Cg := by
    rw [hx ⟨p, hp⟩, ← hX₀eq, ← greenProjection_sub_reloc]
    exact hgb _ ((norm_sub_le _ _).trans (by linarith [hLn p hp]))
  have hbound : |(-relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow S R) x₀.1 -
      finiteCoulomb a Rn (chartSection S (4*R) x₀.1))| ≤ Acon := by
    rw [hen hl, hsec]
    unfold finiteCoulomb
    rw [hsum, Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ p ∈ L, |-(M.charge p.1 * evenGreen B.green_eq (x₀.1 - greenProjection S (relocLatticeSite M p))) +
            M.charge p.1 * ‖X₀ - relocLatticeSite M p‖⁻¹| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ L, |M.charge p.1| * Cg := by
          apply Finset.sum_le_sum
          intro p hp
          have e1 : -(M.charge p.1 * evenGreen B.green_eq (x₀.1 - greenProjection S (relocLatticeSite M p))) +
              M.charge p.1 * ‖X₀ - relocLatticeSite M p‖⁻¹ = -(M.charge p.1 *
              (evenGreen B.green_eq (x₀.1 - greenProjection S (relocLatticeSite M p)) -
                ‖X₀ - relocLatticeSite M p‖⁻¹)) := by ring
          rw [e1, abs_neg, abs_mul]
          exact mul_le_mul_of_nonneg_left (hterm p hp) (abs_nonneg _)
      _ = Acon := by rw [hAcon, ← Finset.sum_mul, mul_comm]
  have hpt := fun q => bounded_piece_pointwise (N := M.q*l^3)
    (relocInsertPiece (relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow S R))
      (fun x => finiteCoulomb a Rn (chartSection S (4*R) x.1)))
    (greenProjection S '' closedBall 0 R) (greenProjection S '' closedBall 0 (3*R))
    (Set.image_mono (closedBall_subset_closedBall (by linarith)))
    (collarField S (mul_pos two_pos hR)) hδ hcK hε x₀ hAc (fun n t y _ => hbound) q
  calc _ ≤ ∫⁻ _q, ENNReal.ofReal (Acon^2 * Kd) ∂B.configurationLaw := lintegral_mono hpt
    _ = ENNReal.ofReal (Acon^2 * Kd) := by rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal ((Acon * Real.sqrt Kd)^2) := by
        congr 1; simp only [mul_pow, Real.sq_sqrt hKd0]


/-! ## The removal piece -/

/-- A two-term pointwise bound for a piece dominated by a constant plus a
one-body profile of the removed position. The constant part is damped as in
`bounded_piece_pointwise`; the profile part keeps one removed-position sum. -/
theorem split_piece_pointwise {N : ℕ} (P : (n : ℕ) → Tag → Tag → SectorConfig n → ℝ)
    (E K : Set Cell) (hEK : E ⊆ K) (c : Cell → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hcK : ∀ θ ∈ K, δ ≤ c θ ^ 4) {ε : ℝ} (hε : 0 < ε) (x₀ : Tag) {A : ℝ} (hA : 0 ≤ A)
    (F : Cell → ℝ) (q : SectorConfig N)
    (hP : ∀ i : Fin N, (q i).1 ∈ E → ∀ n (y : SectorConfig n), |P n x₀ (q i) y| ≤ A + F (q i).1) :
    relocPieceCostAll P E K ε c x₀ q ≤
      ENNReal.ofReal (2*A^2 * (24 * Real.exp (2*ε*δ) / (2*ε*δ)^4)) +
      ENNReal.ofReal (2*(1 + 1/(2*ε*δ))) *
        ∑ i, E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 * ENNReal.ofReal (F (q i).1 ^ 2) := by
  cases N with
  | zero => change (0:ℝ≥0∞) ≤ _; positivity
  | succ n =>
  set a := 2*ε*δ with ha_def
  have ha : 0 < a := by positivity
  set cw := 2*(1 + 1/a) with hcw
  have hcw0 : 0 ≤ cw := by positivity
  have term (i : Fin (n+1)) :
      relocPieceTerm (P n) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) ≤
        relocPieceTerm (fun _ _ _ => Real.sqrt 2 * A) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) +
          ENNReal.ofReal cw * (E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 *
            ENNReal.ofReal (F (q i).1 ^ 2)) := by
    unfold relocPieceTerm cellWeight
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    by_cases hE : (q i).1 ∈ E
    swap
    · simp [hE]
    simp only [Set.indicator_of_mem hE, one_mul]
    set y := (q ∘ Equiv.swap 0 i) ∘ Fin.succ
    set t : ℝ := (tagCount K y : ℝ) with ht
    have ht0 : 0 ≤ t := by positivity
    set S4 := ∑ k, c (y k).1 ^ 4
    have hS4 : δ * t ≤ S4 := by
      rw [ht, tagCount_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => by
        by_cases hj : (y j).1 ∈ K
        · simp [hj, hcK _ hj]
        · simp [hj]; positivity)
    have hW : Real.exp (-ε * S4) ^ 2 ≤ Real.exp (-(a*t)) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [ha_def]; push_cast; nlinarith
    have hdamp : (1 + t) * Real.exp (-(a*t)) ≤ 1 + 1/a := by
      have he := Real.add_one_le_exp (a*t)
      have hpos := Real.exp_pos (a*t)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
      have e1 : (1 + 1/a) * (a*t + 1) = 1 + t + a*t + 1/a := by field_simp; ring
      have h1a : 0 ≤ 1/a := by positivity
      have hat : 0 ≤ a*t := by positivity
      nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1 + 1/a)]
    have hwt : (1 + t) * Real.exp (-ε * S4) ^ 2 ≤ 1 + 1/a :=
      (mul_le_mul_of_nonneg_left hW (by positivity)).trans hdamp
    have hPF := hP i hE n y
    have hsq : (P n x₀ (q i) y)^2 ≤ 2*A^2 + 2*F (q i).1^2 := by
      have h0 : 0 ≤ A + F (q i).1 := (abs_nonneg _).trans hPF
      have h1 : (P n x₀ (q i) y)^2 ≤ (A + F (q i).1)^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hPF 2
      nlinarith [sq_nonneg (A - F (q i).1)]
    have hs2 : (Real.sqrt 2 * A)^2 = 2*A^2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hw0 : 0 ≤ (1 + t) * Real.exp (-ε * S4) ^ 2 := by positivity
    have hreal : (1 + t) * Real.exp (-ε * S4) ^ 2 * (P n x₀ (q i) y)^2 ≤
        (1 + t) * Real.exp (-ε * S4) ^ 2 * (Real.sqrt 2 * A)^2 + cw * F (q i).1^2 := by
      rw [hs2]
      calc _ ≤ (1 + t) * Real.exp (-ε * S4) ^ 2 * (2*A^2 + 2*F (q i).1^2) :=
            mul_le_mul_of_nonneg_left hsq hw0
        _ = (1 + t) * Real.exp (-ε * S4) ^ 2 * (2*A^2) +
            2 * ((1 + t) * Real.exp (-ε * S4) ^ 2) * F (q i).1^2 := by ring
        _ ≤ _ := by
            gcongr
            rw [hcw]; linarith
    rw [← ENNReal.ofReal_mul hcw0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hconst := bounded_piece_pointwise (N := n+1) (fun _ _ _ _ => Real.sqrt 2 * A) E K hEK c hδ hcK hε x₀
    (by positivity : (0:ℝ) ≤ Real.sqrt 2 * A) (fun _ _ _ _ => le_of_eq (abs_of_nonneg (by positivity))) q
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hconst
  unfold relocPieceCostAll relocPieceCost
  calc _ ≤ ∑ i, (relocPieceTerm (fun _ _ _ => Real.sqrt 2 * A) E K (cellWeight ε c) x₀ (q ∘ Equiv.swap 0 i) +
          ENNReal.ofReal cw * (E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 *
            ENNReal.ofReal (F (q i).1 ^ 2))) := Finset.sum_le_sum (fun i _ => term i)
    _ = relocPieceCostAll (fun _ _ _ _ => Real.sqrt 2 * A) E K ε c x₀ q +
          ENNReal.ofReal cw * ∑ i, E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 *
            ENNReal.ofReal (F (q i).1 ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; rfl
    _ ≤ _ := by gcongr

/-- **One-body local Hardy bound in the Gibbs state.** For each
radius, the expected inverse-square distance from the electrons in the
projected `R`-ball to any fixed point of the `4R`-ball is bounded uniformly
in large supercells. This is our own estimate (local Hardy inequality
`∫ |x - z|⁻² |u|² ≤ 4 ∫ |∇(χ u)|²` in each removed coordinate, averaged with
the local kinetic budget of the Gibbs state), not a published input. -/
def CollarOneBodyHardy (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ (R : ℝ), 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop, ∀ (hl : 1 ≤ l)
    (B : GibbsCell M β l hl) (z : Phys), ‖z‖ ≤ 4*R →
    (∫⁻ q, ∑ i, (greenProjection (Λ.supercell l hl) '' closedBall 0 R).indicator
        (fun _ => (1:ℝ≥0∞)) (q i).1 *
      ENNReal.ofReal (‖hardyChartPosition (Λ.supercell l hl) relocChartBase (q i).1 - z‖⁻¹ ^ 2)
      ∂B.configurationLaw) ≤ ENNReal.ofReal C

set_option maxHeartbeats 1000000 in
/-- **The nuclear removal piece from the one-body Hardy bound.** -/
theorem collarNuclearRemovalCost_of_hardy {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hH : CollarOneBodyHardy Λ M β) : CollarNuclearRemovalCost Λ M β := by
  classical
  intro R hR ε hε
  obtain ⟨L, hLn, henum⟩ := near_nuclei_enum M hR
  obtain ⟨δc, hδc, hplat⟩ := collarBump_window_pos hR
  set δ := δc^4 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨Cg, hCg, egreen⟩ := green_window_rep Λ (ρ := 7*R) (by positivity)
  obtain ⟨CH, hCH, hHl⟩ := hH R hR
  set A := Cg * ∑ p ∈ L, |M.charge p.1| with hAdef
  have hA : 0 ≤ A := mul_nonneg hCg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set Kd := 24 * Real.exp (2*ε*δ) / (2*ε*δ)^4 with hKd
  set cw := 2*(1 + 1/(2*ε*δ)) with hcw
  have hcw0 : 0 ≤ cw := by positivity
  set Tot := 2*A^2*Kd + cw * (∑ p ∈ L, (L.card:ℝ) * M.charge p.1 ^ 2 * CH) with hTot
  have hTot0 : 0 ≤ Tot := by positivity
  refine ⟨Real.sqrt Tot, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [egreen, eventually_chart_fits Λ (R := R), eventually_coord_small Λ (4*R), henum, hHl]
    with l hgl fitl smalll hen hHy
  intro hl B
  have fit := fitl hl
  have small := smalll hl
  let S := Λ.supercell l hl
  obtain ⟨g, hgB, hgb⟩ := hgl hl B.green_eq
  have hgG : evenGreen B.green_eq =ᵐ[μcell] g := (evenGreen_ae B.green_eq).trans hgB.symm
  set pos := hardyChartPosition S relocChartBase with hposdef
  have hpos (y : Phys) (hy : ‖y‖ ≤ 4*R) : pos (greenProjection S y) = y :=
    (hardyChartPosition_of_small S y (small y hy)).1
  have hproj (θ : Cell) : greenProjection S (pos θ) = θ := hardyChartPosition_project S _ θ
  have hpm : Measurable pos := (measurePreserving_hardyChartPosition S _).measurable
  set E := greenProjection S '' closedBall 0 R with hEdef
  have hEm : MeasurableSet E := by
    rw [hEdef, projection_closedBall_eq S (by positivity : (0:ℝ) ≤ 4*R) fit (by linarith)]
    exact (chartSection_spec S (by positivity) fit).1 measurableSet_closedBall
  have hEn (θ : Cell) (hθ : θ ∈ E) : ‖pos θ‖ ≤ R := by
    obtain ⟨y, hy, rfl⟩ := hθ
    have hy' := mem_closedBall_zero_iff.mp hy
    rw [hpos y (by linarith)]; exact hy'
  obtain ⟨cb, cval, -⟩ := collarField_spec S (mul_pos two_pos hR) (by linarith)
  have hcK : ∀ θ ∈ greenProjection S '' closedBall 0 (3*R),
      δ ≤ collarField S (mul_pos two_pos hR) θ ^ 4 := by
    rintro θ ⟨y, hy, rfl⟩
    have h1 : δc ≤ collarField S (mul_pos two_pos hR) (greenProjection S y) :=
      (hplat y (closedBall_subset_closedBall (by linarith) hy)).trans_eq
        (cval y (closedBall_subset_closedBall (by linarith) hy)).symm
    exact pow_le_pow_left₀ hδc.le h1 4
  let zp (p : M.Site × (Fin 3 → ℤ)) := relocLatticeSite M p
  let F : Cell → ℝ := fun θ => ∑ p ∈ L, |M.charge p.1| * ‖pos θ - zp p‖⁻¹
  -- a.e. agreement of the Green representative at the removed positions
  have hae : ∀ᵐ q ∂B.configurationLaw, ∀ i : Fin (M.q*l^3), ∀ p : L,
      evenGreen B.green_eq ((q i).1 - greenProjection S (zp p.1)) =
        g ((q i).1 - greenProjection S (zp p.1)) := by
    have h0 : ∀ᵐ q ∂fermionConfigMeasure S (M.q*l^3), ∀ i : Fin (M.q*l^3), ∀ p : L,
        evenGreen B.green_eq ((q i).1 - greenProjection S (zp p.1)) =
          g ((q i).1 - greenProjection S (zp p.1)) := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro p
      exact ((reloc_shift_qmp S _).comp (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin (M.q*l^3) => spaceSpinMeasure S) i)).ae_eq_comp hgG
    exact B.configurationLaw_ac.ae_le h0
  refine ae_of_all _ (fun x₀ _ => ?_)
  -- the pointwise bound
  have hpt : ∀ᵐ q ∂B.configurationLaw,
      collarPieceCost M B hR ε (relocRemovePiece
        (relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow S R))) x₀ q ≤
      ENNReal.ofReal (2*A^2*Kd) + ENNReal.ofReal cw *
        ∑ p ∈ L, ENNReal.ofReal ((L.card:ℝ) * M.charge p.1 ^ 2) *
          ∑ i, E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 *
            ENNReal.ofReal (‖pos (q i).1 - zp p‖⁻¹ ^ 2) := by
    filter_upwards [hae] with q hq
    have hP : ∀ i : Fin (M.q*l^3), (q i).1 ∈ E → ∀ n (y : SectorConfig n),
        |relocRemovePiece (relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow S R))
          n x₀ (q i) y| ≤ A + F (q i).1 := by
      intro i hi n y
      show |relocWindowNuclear M l hl (evenGreen B.green_eq) (collarNearWindow S R) (q i).1| ≤ _
      rw [hen hl]
      have hθ := hEn _ hi
      calc _ ≤ ∑ p ∈ L, |M.charge p.1 * evenGreen B.green_eq ((q i).1 - greenProjection S (zp p))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ L, (|M.charge p.1| * Cg + |M.charge p.1| * ‖pos (q i).1 - zp p‖⁻¹) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [abs_mul, ← mul_add]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have e1 : (q i).1 - greenProjection S (zp p) = greenProjection S (pos (q i).1 - zp p) := by
              rw [greenProjection_sub_reloc, hproj]
            have hb := hgb (pos (q i).1 - zp p)
              ((norm_sub_le _ _).trans (by linarith [hLn p hp]))
            rw [hq i ⟨p, hp⟩, e1]
            have h2 := abs_sub_abs_le_abs_sub (g (greenProjection S (pos (q i).1 - zp p)))
              (‖pos (q i).1 - zp p‖⁻¹)
            rw [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at h2
            linarith
        _ = A + F (q i).1 := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm]
    have h1 := split_piece_pointwise (N := M.q*l^3) _ E (greenProjection S '' closedBall 0 (3*R))
      (Set.image_mono (closedBall_subset_closedBall (by linarith))) _ hδ hcK hε x₀ hA F q hP
    refine h1.trans ?_
    gcongr
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : (q i).1 ∈ E
    swap
    · simp [hi]
    simp only [Set.indicator_of_mem hi, one_mul]
    have hFsq : F (q i).1 ^ 2 ≤ ∑ p ∈ L, (L.card:ℝ) * M.charge p.1 ^ 2 * ‖pos (q i).1 - zp p‖⁻¹ ^ 2 := by
      have hc := sq_sum_le_card_mul_sum_sq (s := L)
        (f := fun p => |M.charge p.1| * ‖pos (q i).1 - zp p‖⁻¹)
      refine hc.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [mul_pow, sq_abs]; ring
    calc ENNReal.ofReal (F (q i).1 ^ 2)
        ≤ ENNReal.ofReal (∑ p ∈ L, (L.card:ℝ) * M.charge p.1 ^ 2 * ‖pos (q i).1 - zp p‖⁻¹ ^ 2) :=
          ENNReal.ofReal_le_ofReal hFsq
      _ = ∑ p ∈ L, ENNReal.ofReal ((L.card:ℝ) * M.charge p.1 ^ 2) *
            ENNReal.ofReal (‖pos (q i).1 - zp p‖⁻¹ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity)]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          exact ENNReal.ofReal_mul (by positivity)
  -- measurability of the Hardy integrands
  have hHm (z : Phys) : Measurable (fun q : SectorConfig (M.q*l^3) => ∑ i, E.indicator
      (fun _ => (1:ℝ≥0∞)) (q i).1 * ENNReal.ofReal (‖pos (q i).1 - z‖⁻¹ ^ 2)) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    have hqi : Measurable (fun q : SectorConfig (M.q*l^3) => (q i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    refine Measurable.mul ((measurable_const.indicator hEm).comp hqi) ?_
    exact ((((hpm.comp hqi).sub_const z).norm.inv).pow_const 2).ennreal_ofReal
  calc _ ≤ ∫⁻ q, (ENNReal.ofReal (2*A^2*Kd) + ENNReal.ofReal cw *
        ∑ p ∈ L, ENNReal.ofReal ((L.card:ℝ) * M.charge p.1 ^ 2) *
          ∑ i, E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 *
            ENNReal.ofReal (‖pos (q i).1 - zp p‖⁻¹ ^ 2)) ∂B.configurationLaw := lintegral_mono_ae hpt
    _ = ENNReal.ofReal (2*A^2*Kd) + ENNReal.ofReal cw *
        ∑ p ∈ L, ENNReal.ofReal ((L.card:ℝ) * M.charge p.1 ^ 2) *
          ∫⁻ q, ∑ i, E.indicator (fun _ => (1:ℝ≥0∞)) (q i).1 *
            ENNReal.ofReal (‖pos (q i).1 - zp p‖⁻¹ ^ 2) ∂B.configurationLaw := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ (Finset.measurable_sum _ (fun p _ => (hHm (zp p)).const_mul _)),
          lintegral_finsetSum _ (fun p _ => (hHm (zp p)).const_mul _)]
        congr 2
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [lintegral_const_mul _ (hHm (zp p))]
    _ ≤ ENNReal.ofReal (2*A^2*Kd) + ENNReal.ofReal cw *
        ∑ p ∈ L, ENNReal.ofReal ((L.card:ℝ) * M.charge p.1 ^ 2) * ENNReal.ofReal CH := by
        gcongr with p hp
        exact hHy hl B (zp p) ((hLn p hp).trans (by linarith))
    _ = ENNReal.ofReal ((Real.sqrt Tot)^2) := by
        rw [Real.sq_sqrt hTot0, hTot, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hcw0, ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity)]
        congr 2
        refine Finset.sum_congr rfl (fun p _ => ?_)
        exact (ENNReal.ofReal_mul (by positivity)).symm


/-! ## Assembly -/

/-- **`CollarRelocationCost` from the far field and the one-body Hardy bound.**
The near-pair piece and the nuclear insertion piece are proved; the nuclear
removal piece reduces to `CollarOneBodyHardy`. -/
theorem collarRelocationCost_of_far_hardy {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hN : NewtonEnclosedMassLaw) (hFar : CollarFarFieldCost Λ M β)
    (hH : CollarOneBodyHardy Λ M β) : CollarRelocationCost Λ M β :=
  collarRelocationCost_of_pieces M (collarNearPairCost_of_budget M hβ hN) hFar
    (collarNuclearRemovalCost_of_hardy M hH) (collarNuclearInsertCost_proved M β)

end ThermalCrystals.PhysicalBoundary
