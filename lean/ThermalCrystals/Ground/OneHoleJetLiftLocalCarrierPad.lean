import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierTransport

/-! # Uniform estimates for both branches and all coordinate deletions

The plateau, its support and every derivative bound are fixed before
the cell. On a projected row a first deletion uses the preceding
angular floor. A second deletion is one order cheaper.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "Word" => List (Fin 3)
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private LiftRegularity.order_sub from ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource

theorem oneHole_carrier_uniform {Λ : Lattice} {M : NeutralMotif Λ} (f : OneHoleChartFamily M)
    (k s : Word → ℕ) (n : ℕ) (τ : Cutoff 3) (R : ℝ) (sub : tsupport (⇑τ) ⊆ ball 0 R)
    (paid : ∀ w : List (Fin 3), w.length < n → OneHoleWordAt f (k w) (s w) (oneHoleWordCut τ w)) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
    ∀ U : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)),
      (∀ᵐ x ∂volume, x ∈ ball 0 R → U x = f l hl E x) →
      ∀ w : List (Fin 3), w.length < n →
        OneHoleModeOrder (s w) (angularTail (k w) (oneHoleWordValue τ U w)) B := by
  let W := {w : List (Fin 3) | w.length < n}
  have fin : W.Finite := (List.finite_length_le (Fin 3) n).subset
    (fun w hw => (show w.length < n from hw).le)
  letI : Finite W := fin.to_subtype
  choose b t hb row using fun w : W => paid w.val w.property
  obtain ⟨T,bd⟩ := (Set.finite_range b).bddAbove
  obtain ⟨L,lim⟩ := (Set.finite_range t).bddAbove
  refine ⟨max 0 T,L,le_max_left _ _,?_⟩
  intro l hl hL E U read w hw
  let a : W := ⟨w,hw⟩
  obtain ⟨u,r,c⟩ := row a l hl ((lim ⟨a,rfl⟩).trans hL) E
  have eq : oneHoleWordValue τ U w = u := by
    apply Lp.ext
    filter_upwards [cutColumn_ae (oneHoleWordCut τ w) U,r,read] with x e y h
    change cutColumn (oneHoleWordCut τ w) U x = u x
    rw [e,y]
    change oneHoleWordCut τ w x • U x = oneHoleWordCut τ w x • f l hl E x
    by_cases hx : x ∈ tsupport (⇑(oneHoleWordCut τ w))
    · rw [h (sub (oneHole_word_support τ w hx))]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,zero_smul]
  rw [eq]
  exact oneHole_order_mono c ((bd ⟨a,rfl⟩).trans (le_max_right _ _))


private theorem carrier_axes (s : ℕ) (ψ : Cutoff 3) :
    ∃ A : ℝ, ∀ i, OneHoleLocalCap (s+2) (oneHoleCoordCut ψ i) A := by
  choose D hD cap using fun i => oneHole_local_cap (s+2) (oneHoleCoordCut ψ i)
  obtain ⟨A,b⟩ := (Set.finite_range D).bddAbove
  exact ⟨A,fun i => LiftRegularity.oneHole_cap_up (cap i) (b ⟨i,rfl⟩)⟩

private def carrierDriftCost (s : ℕ) (Z : ℝ) (χ τ : Cutoff 3) (D A X Y B : ℝ) (w : Word) :=
  if w.length+1 = s then
    3 * oneHoleWordDirectionCost Z τ (oneHoleWordRawCost χ B) w +
      oneHoleWordCutCost w.length s 0 D A B B B
  else
    oneHoleWordDriftCost s w.length Z D X + oneHoleWordCutCost w.length s s D A X Y X

private theorem carrier_drift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (s : ℕ) (Z : ℝ) (χ τ ψ : Cutoff 3)
    (rad : ∃ h : ℝ → ℝ, ∀ x, χ x = h ‖x‖) (sym : ∃ h : ℝ → ℝ, ∀ x, ψ x = h ‖x‖)
    (flat : ∀ x ∈ tsupport (⇑χ), τ x = 1)
    (outer : ∀ x ∈ tsupport (⇑τ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (U : Column 3 H) (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN U (fun j => g j))
    {D A X Y B : ℝ} (cap : OneHoleLocalCap (s+2) χ D)
    (axes : ∀ i, OneHoleLocalCap (s+2) (oneHoleCoordCut ψ i) A)
    (high : ∀ w : Word, w.length < s →
      OneHoleModeOrder (s+1) (angularTail (oneHoleLedgerFloor s w) (oneHoleWordValue τ U w)) X)
    (first : ∀ w : Word, w.length < s-1 →
      OneHoleModeOrder (s+1) (angularTail (s-1) (oneHoleWordValue τ U w)) Y)
    (full : ∀ w : Word, w.length < s →
      OneHoleModeOrder (min (w.length+3) (s+1)) (oneHoleWordValue τ U w) B)
    (w : Word) (hw : w.length < s) :
    OneHoleModeOrder s (angularTail (oneHoleLedgerFloor s w)
      (oneHoleDriftCut Z (oneHoleWordCut χ w) (oneHoleWordValue τ U []) (oneHoleWordGrad τ U g [])))
      (carrierDriftCost s Z χ τ D A X Y B w) := by
  have inc : tsupport (⇑χ) ⊆ tsupport (⇑τ) := by
    intro x hx
    exact subset_tsupport _ (show τ x ≠ 0 by rw [flat x hx]; norm_num)
  by_cases last : w.length+1 = s
  · have low (v : Word) (hv : v.length ≤ w.length) :
        OneHoleModeOrder (v.length+2) (oneHoleWordValue τ U v) B := by
      have a := full v (by omega)
      by_cases eq : v.length = w.length
      · rw [show min (v.length+3) (s+1) = v.length+2 by omega] at a
        exact a
      rw [show min (v.length+3) (s+1) = (v.length+2)+1 by omega] at a
      exact oneHole_order_down a
    have drift := oneHole_word_full_radial χ τ flat U g weak w Z low
    rw [last] at drift
    have cut := oneHole_word_error_order s 0 w.length χ τ ψ rad sym outer inc U g weak
      (X := B) (Y := B) (T := B) cap axes
      (fun v hv => by
        have a := full v (by omega)
        rw [show min (v.length+3) (s+1) = s+1 by omega] at a
        simpa [angularTail] using a)
      (fun v hv => by
        have a := full v (by omega)
        rw [show min (v.length+3) (s+1) = s+1 by omega] at a
        simpa [angularTail] using a)
      (fun v hv => by
        have a := full v (by omega)
        rw [show min (v.length+3) (s+1) = s by omega] at a
        simpa [angularTail] using a) w rfl
    have neg := oneHole_order_scale drift (-1)
    rw [neg_one_smul,abs_neg,abs_one,one_mul] at neg
    rw [oneHoleLedgerFloor,if_pos last,carrierDriftCost,if_pos last]
    simp [angularTail] at cut ⊢
    exact LiftRegularity.order_sub neg cut
  have top (v : Word) (hv : v.length ≤ w.length) :
      OneHoleModeOrder (s+1) (angularTail s (oneHoleWordValue τ U v)) X := by
    have h := high v (by omega)
    rw [oneHoleLedgerFloor,if_neg (show v.length+1 ≠ s by omega)] at h
    exact h
  have cut := oneHole_word_error_order s s w.length χ τ ψ rad sym outer inc U g weak
    (X := X) (Y := Y) (T := X) cap axes (fun v hv => top v hv.le)
    (fun v hv => first v (by omega)) (fun v hv => oneHole_order_down (top v (by omega))) w rfl
  have drift := oneHole_word_radial_order s (s-1) (by omega) Z χ τ rad U g weak w
    (LiftRegularity.oneHole_cap_down (LiftRegularity.oneHole_cap_down cap)) (X := X) (by
      rw [show s-1+1 = s by omega]
      exact top w le_rfl)
  rw [show s-1+1 = s by omega] at drift
  have neg := oneHole_order_scale drift (-1)
  rw [neg_one_smul,abs_neg,abs_one,one_mul] at neg
  rw [oneHoleLedgerFloor,if_neg last,carrierDriftCost,if_neg last,oneHoleDriftCut,map_sub,map_neg]
  exact LiftRegularity.order_sub neg cut

theorem OneHoleCarrierOld.rest {Λ : Lattice} {M : NeutralMotif Λ} {f : OneHoleChartFamily M}
    {R : ℝ} {s : ℕ} (old : OneHoleCarrierOld f R s) (hR : 0 < R) (Z : ℝ)
    (χ : Cutoff 3) (sub : tsupport (⇑χ) ⊆ ball 0 R) (rad : ∃ a : ℝ → ℝ, ∀ x, χ x = a ‖x‖) :
    ∃ (r P : ℝ) (L : ℕ), r < R ∧ tsupport (⇑χ) ⊆ ball 0 r ∧
    ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ E : GroundCell M l hl,
      let H := ColumnSpace (Λ.supercell l hl) (spectators M l)
      ∀ (U : Column 3 H) (g : Fin 3 → Column 3 H),
        HasHilbertWeakGradientN U (fun j => g j) →
        (∀ᵐ x ∂volume, x ∈ ball 0 R → U x = f l hl E x) →
        ∃ (V : Column 3 H) (d : Fin 3 → Column 3 H),
          (∀ᵐ x ∂volume, x ∈ ball 0 r → V x = U x) ∧
          HasHilbertWeakGradientN V (fun j => d j) ∧
          ∀ w : Word, w.length < s →
          OneHoleModeOrder s (angularTail (oneHoleLedgerFloor s w)
            (oneHoleDriftCut Z (oneHoleWordCut χ w) V d)) P := by
  refine Classical.byContradiction fun hne1 => ?_
  obtain ⟨r,pos,lt,inside⟩ := LiftRegularity.cutoff_smaller_radius χ hR sub
  apply hne1
  let b := (r+R)/2
  have mid : r < b := by unfold b; linarith
  have outer : b < R := by unfold b; linarith
  refine Classical.byContradiction fun hne2 => ?_
  obtain ⟨τ,supp,flat,radτ⟩ := oneHole_regular_pad 3 pos
    (show r < (r+b)/2 by linarith) (show (r+b)/2 < b by linarith)
  obtain ⟨ψ,_,flat',radψ⟩ := oneHole_regular_pad 3 (pos.trans mid)
    (show b < (b+R)/2 by linarith) (show (b+R)/2 < R by linarith)
  apply hne2
  have subτ := supp.trans (ball_subset_ball outer.le)
  refine Classical.byContradiction fun hne3 => ?_
  obtain ⟨full,first⟩ := old τ subτ radτ
  obtain ⟨X,L₁,_,a⟩ := oneHole_carrier_uniform f (oneHoleLedgerFloor s) (fun _ => s+1)
    s τ R subτ (old.top τ subτ radτ)
  obtain ⟨Y,L₂,_,c⟩ := oneHole_carrier_uniform f (fun _ => s-1) (fun _ => s+1)
    (s-1) τ R subτ (fun v hv => first v (by omega))
  obtain ⟨B,L₃,_,e⟩ := oneHole_carrier_uniform f (fun _ => 0) (fun v => min (v.length+3) (s+1))
    s τ R subτ (fun v hv => (full v hv).at_zero)
  obtain ⟨D,_,cap⟩ := oneHole_local_cap (s+2) χ
  obtain ⟨A,axes⟩ := carrier_axes s ψ
  apply hne3
  let W := {w : Word | w.length ≤ s}
  letI : Finite W := (List.finite_length_le (Fin 3) s).to_subtype
  refine Classical.byContradiction fun hne4 => ?_
  obtain ⟨P,bd⟩ := (Set.finite_range (fun w : W => carrierDriftCost s Z χ τ D A X Y B w.val)).bddAbove
  apply hne4
  refine ⟨r,P,max L₁ (max L₂ L₃),lt,inside,?_⟩
  intro l hl hL E H U g weak read
  refine Classical.byContradiction fun hne5 => ?_
  obtain ⟨l₁,l₂,l₃⟩ : L₁ ≤ l ∧ L₂ ≤ l ∧ L₃ ≤ l := by simpa only [max_le_iff] using hL
  apply hne5
  refine ⟨oneHoleWordValue τ U [],oneHoleWordGrad τ U g [],?_,oneHole_word_weak τ U g weak [],?_⟩
  · filter_upwards [cutColumn_eq_of_one τ U] with x h hx
    exact h (flat x hx).eq_of_nhds
  intro w hw
  have pay := carrier_drift s Z χ τ ψ rad radψ (fun x hx => (flat x (inside hx)).eq_of_nhds)
    (fun x hx => flat' x (supp hx)) U g weak cap axes (a l hl l₁ E U read)
    (c l hl l₂ E U read) (B := B)
    (fun v hv => by simpa [angularTail] using e l hl l₃ E U read v hv) w hw
  exact oneHole_order_mono pay (bd ⟨⟨w,hw.le⟩,rfl⟩)

end ThermalCrystals.Ground
