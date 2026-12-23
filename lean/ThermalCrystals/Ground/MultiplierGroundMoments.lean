module

public import ThermalCrystals.Ground.MultiplierObservableLaw
public import ThermalCrystals.Ground.MultiplierStep
public import ThermalCrystals.Ground.MultiplierCountChart
public import ThermalCrystals.Ground.MultiplierTagLadder

/-! # Uniform weighted moments of the spectator field at two tags -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.Ground
open Interacting ColumnRegularity

/-- The radius of the spectator cutoff at index `j`, before division by cell size. -/
def fieldLadderRadius (δ : ℝ) (j : ℕ) : ℝ := δ/2^j

/-- A ground-state sample with a supercell of the required minimum size. -/
private structure FieldSample {Λ : Lattice} (M : NeutralMotif Λ) (L : ℕ) (c R : Phys) (a : ℝ) where
  l : ℕ
  large : L ≤ l
  hl : 1 ≤ l
  Γ : GroundCell M l hl
  enough : 2 ≤ M.q*l^3
  green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green
  site : Phys
  which : site=c ∨ site=R
  displacement : Phys
  near : ‖displacement‖ < a
  k : Fin 3

/-- Every additional power of the field requires one additional step in the finite
tag and spectator cutoffs. The moment constant precedes all cell sizes, canonical
ground mixtures, observation points in either ball, and all Cartesian components. -/
theorem GroundCell.twoColumn_field_moments {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}
    (hne : c ≠ R) (depth : ℕ) : ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ (η : NeutralSmear) {r : ℝ}, GreenSmear r η.profile → r ≤ a →
    ∃ L : ℕ, ∃ ladder : ∀ l, L ≤ l → ∀ hl : 1 ≤ l,
      FieldTagLadder (Λ.supercell l hl) depth c R (a/2) a A,
    ∀ (p : ℕ) (b : ℝ) (j : Fin (depth+1)), (j:ℕ)+p ≤ depth → ∃ C : ℝ≥0,
    ∀ l (large : L ≤ l) (hl : 1 ≤ l) (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
      (_green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (site v : Phys), (site=c ∨ site=R) → ‖v‖ < a → ∀ k : Fin 3,
    let S := Λ.supercell l hl
    let x := greenProjection S c
    let y := greenProjection S R
    let m := Γ.restoredFieldSymbol η site v k
    let s := fun w : Euclid 6 × TwoColumnIndex (M.q*l^3-2) =>
      twoHoleCountMajorant l x y (fun i => (w.2.2.2.2 i).1)
    ∫⁻ w, ENNReal.ofReal (fieldBracket (m w.2.2.2.2))^p * ENNReal.ofReal (s w)^b
      ∂Γ.twoColumnFieldMeasure hn ((ladder l large hl).cut j) x y (fieldLadderRadius δ j/l) ≤ C := by
  classical
  obtain ⟨δ₀,h₀,main⟩ := GroundCell.twoColumn_field_step M hne
  refine ⟨δ₀,h₀,?_⟩
  intro δ hδ small
  let I := Fin (depth+1)
  let ρ (i : I) := fieldLadderRadius δ ((i:ℕ)+1)
  have pos (i : I) : 0 < ρ i := div_pos hδ (by positivity)
  have below (i : I) : ρ i ≤ δ₀ :=
    (div_le_self hδ.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans small
  choose rad radpos step using fun i : I => main (ρ i) (pos i) (below i)
  let a := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) rad
  have ha : 0 < a := (Finset.lt_inf'_iff _).mpr fun i _ => radpos i
  have shr (i : I) : a ≤ rad i := Finset.inf'_le _ (Finset.mem_univ i)
  obtain ⟨A,hA,L₀,charts⟩ := exists_fieldTagLadder Λ depth (half_pos ha) (half_lt_self ha)
  refine ⟨a,ha,A,hA,?_⟩
  intro η r hr ra
  choose T L₁ one using fun i : I => step i η hr (ra.trans (shr i)) A hA
  let L := L₀ + ∑ i, L₁ i
  have Linit : L₀ ≤ L := Nat.le_add_right ..
  have Lstep (i : I) : L₁ i ≤ L :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (L₁ j)) (Finset.mem_univ i)).trans (Nat.le_add_left ..)
  let lad l (large : L ≤ l) (hl : 1 ≤ l) := Classical.choice (charts l (Linit.trans large) hl c R)
  refine ⟨L,lad,?_⟩
  let E := FieldSample M L c R a
  let Ω (i : E) := Euclid 6 × TwoColumnIndex (M.q*i.l^3-2)
  let ix (j : ℕ) : I := ⟨min j depth,by omega⟩
  let mu (i : E) (j : ℕ) : Measure (Ω i) := i.Γ.twoColumnFieldMeasure i.enough
    ((lad i.l i.large i.hl).cut (ix j)) (greenProjection (Λ.supercell i.l i.hl) c) (greenProjection (Λ.supercell i.l i.hl) R) (fieldLadderRadius δ j/i.l)
  let F (i : E) (w : Ω i) := i.Γ.restoredFieldSymbol η i.site i.displacement i.k w.2.2.2.2
  let s (i : E) (w : Ω i) := twoHoleCountMajorant i.l (greenProjection (Λ.supercell i.l i.hl) c)
    (greenProjection (Λ.supercell i.l i.hl) R) (fun k => (w.2.2.2.2 k).1)
  have mc (i : E) : Measurable (fun w : Ω i => w.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have mf (i : E) : Measurable (F i) := (i.Γ.restoredFieldSymbol η i.site i.displacement i.k).continuous.measurable.comp (mc i)
  have ms (i : E) : Measurable (s i) := (SpectatorSymbol.rep (Λ.supercell i.l i.hl) _ (SpectatorSymbol.countSmooth
    (Λ.supercell i.l i.hl) i.l (greenProjection (Λ.supercell i.l i.hl) c) (greenProjection (Λ.supercell i.l i.hl) R) (M.q*i.l^3-2))).continuous.measurable.comp (mc i)
  have hs (i : E) (w : Ω i) : 1 ≤ s i w := one_le_twoHoleCountMajorant ..
  have counts (b j : ℕ) (_ : j ≤ depth) : ∃ C : ℝ≥0, ∀ i : E, (∫⁻ w, ENNReal.ofReal (s i w)^b ∂mu i j) ≤ C := by
    obtain ⟨C,hC⟩ := GroundCell.twoColumnFieldMeasure_count M a a b
    refine ⟨C,fun i => ?_⟩
    let h := lad i.l i.large i.hl
    exact hC i.Γ i.enough _ c R _ (h.support (ix j)).1 (h.support (ix j)).2 (h.range (ix j))
  have stepBound : ∃ C : ℝ≥0, ∀ i : E, ∀ j, j < depth → ∀ t : FieldTest,
    t.pair (F i) (s i) (mu i j) ≤ C*t.totalBound (F i) (s i) (mu i (j+1)) := by
    refine ⟨∑ i, T i,?_⟩
    intro i j hj t
    let u : Fin depth := ⟨j,hj⟩
    let h := lad i.l i.large i.hl
    have h₁ : ix j=u.castSucc := Fin.ext (min_eq_left hj.le)
    have h₂ : ix (j+1)=u.succ := Fin.ext (min_eq_left (by omega))
    have cap := one u.castSucc i.l ((Lstep _).trans i.large) i.hl i.Γ i.enough i.green (h.cut u.castSucc) (h.cut u.succ)
      (h.green _).1 (h.green _).2 ((h.support _).1.trans (closedBall_subset_closedBall (shr _)))
      ((h.support _).2.trans (closedBall_subset_closedBall (shr _))) (h.mass u) (h.gradient u)
      i.site i.displacement i.which (i.near.trans_le (shr _)) i.k t
    have radius : 2*(ρ u.castSucc/i.l)=fieldLadderRadius δ j/i.l := by
      change 2*(δ/2^(j+1)/(i.l:ℝ))=δ/2^j/(i.l:ℝ)
      rw [pow_succ]
      ring
    unfold mu
    rw [h₁,h₂,←radius]
    have leT : T u.castSucc ≤ ∑ i, T i := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ _)
    exact cap.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr leT) _)
  intro p b j hj
  obtain ⟨b₀,hb⟩ := exists_nat_ge b
  obtain ⟨C,cap⟩ := multiplierMoments_of_steps mu F s mf ms hs depth counts stepBound p b₀ j hj
  refine ⟨C,?_⟩
  intro l large hl Γ hn green site v which hv k S x y m count
  let i : E := ⟨l,large,hl,Γ,hn,green,site,which,v,hv,k⟩
  have hj' : ix j = j := Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
  have H := cap i
  simp only [mu,hj'] at H
  apply le_trans (b := ∫⁻ w : Ω i, multiplierDensity (F i) (s i) p b₀ w
    ∂Γ.twoColumnFieldMeasure hn ((lad l large hl).cut j) x y (fieldLadderRadius δ j/l)) _ H
  apply lintegral_mono
  intro w
  have h := ENNReal.rpow_le_rpow_of_exponent_le (x:=ENNReal.ofReal (s i w))
    (by simpa using ENNReal.ofReal_le_ofReal (hs i w)) hb
  rw [ENNReal.rpow_natCast] at h
  exact mul_le_mul_right h _

end ThermalCrystals.Ground
