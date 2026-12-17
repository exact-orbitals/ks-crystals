import ThermalCrystals.Ground.OneHoleJetLiftDoubleProduct
import ThermalCrystals.Ground.OneHoleJetLiftTagRegauge
import ThermalCrystals.Ground.OneHoleJetLiftKinetic
import ThermalCrystals.Ground.OneHoleJetLiftResolvent

/-! # The actual two-step energy on the full gauged tag

The main row has mask m+6. Its IMS loss has mask m+5 and count q+1.
Moving a field power through the signed multiplication instead gives
mask m+5 and field p+1, with its own m+4, q+1 loss. Both equations
act on the very same representative of the quarter-width row.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private reciprocal_action from ThermalCrystals.Ground.OneHoleJetLiftKinetic
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

private theorem tag_cut_split {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : H →L[ℝ] H) (φ : Cutoff 3) (X Y E : Column 3 H) :
    K.compLpL 2 volume (cutColumn φ (X+Y) - E) =
      tagMaskedColumn φ K X + K.compLpL 2 volume (cutColumn φ Y - E) := by
  let T := K.compLpL 2 (volume : Measure (Space 3))
  have add : cutColumn φ (X+Y) = cutColumn φ X + cutColumn φ Y :=
    map_add (tagCutMap (H := H) φ) X Y
  have cut : T (cutColumn φ X) = tagMaskedColumn φ K X := cutColumn_compLp K φ X
  have sub : cutColumn φ (X+Y) - E = cutColumn φ X + (cutColumn φ Y - E) :=
    (congrArg (fun u => u - E) add).trans (add_sub_assoc _ _ _)
  exact (congrArg T sub).trans ((map_add T (cutColumn φ X) (cutColumn φ Y - E)).trans
    (congrArg (fun u => u + T (cutColumn φ Y - E)) cut))

private theorem tag_split {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (K : H →L[ℝ] H) (Z t : ℝ) (v : energyGraph 3 I)
    (A : Column 3 H) (φ : Cutoff 3) :
    K.compLpL 2 volume (cutColumn φ (originalDriftForcing I Z (⇑A) v) - chartError I φ v) =
      tagMaskedColumn φ K (A - t • energyValue I v) +
        K.compLpL 2 volume (cutColumn φ
          (originalDriftForcing I Z (⇑(t • energyValue I v)) v) - chartError I φ v) := by
  have val (u : Column 3 H) : jetColumn (⇑u) = u := by simp [jetColumn,Lp.memLp]
  have eq : originalDriftForcing I Z (⇑A) v =
      (A - t • energyValue I v) + originalDriftForcing I Z (⇑(t • energyValue I v)) v := by
    unfold originalDriftForcing
    rw [val,val]
    abel
  rw [eq]
  exact tag_cut_split K φ _ _ _

end LiftRegularity

/-- This operator contains the sign and the reciprocal field. Its
argument already carries one extra field power and one fewer mask. -/
def oneHoleSignedTagOp {S : Lattice} {n : ℕ}
    (L : ColumnSpace S n →L[ℝ] ColumnSpace S n) (β : Phys → Rep n) (x : Phys) :
    ColumnSpace S n →L[ℝ] ColumnSpace S n :=
  (-L).comp ((gateCLM S n (β x)).restrictScalars ℝ)

-- Cancel the real scalar shift before applying either spectator gate.
private theorem double_tag_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A V : Column 3 H) (t : ℝ) (X : Phys → H → H) {R : ℝ}
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 R → A x = (t : ℂ) • V x - X x (V x)) :
    ∀ᵐ x ∂volume, x ∈ ball 0 R → (A - t • V : Column 3 H) x = -X x (V x) := by
  filter_upwards [Lp.coeFn_sub A (t • V),Lp.coeFn_smul t V,act] with x sub sc eq hx
  have scale : (t : ℂ) • V x = t • V x := IsScalarTower.algebraMap_smul ℂ t (V x)
  rw [sub,Pi.sub_apply,sc,Pi.smul_apply,eq hx,scale,sub_right_comm,sub_self,zero_sub]

section
variable {S : Lattice} {n : ℕ}
local notation "Y" => ColumnSpace S n

private theorem double_tag_source (K K' L : Y →L[ℝ] Y) (β : Phys → Rep n)
    (A V : Column 3 Y) (t : ℝ) {R : ℝ} (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (act : ∀ᵐ x ∂volume, x ∈ ball 0 R → A x = (t : ℂ) • V x - columnMult S (β x) (V x))
    (restore : ∀ x, L (columnMult S (β x) (K' (V x))) = K (columnMult S (β x) (V x))) :
    ∀ᵐ x ∂volume, tagMaskedColumn φ K (A - t • V) x =
      oneHoleSignedTagOp L β x (tagMaskedColumn φ K' V x) := by
  filter_upwards [tagMaskedColumn_ae φ K (A - t • V),tagMaskedColumn_ae φ K' V,
    double_tag_sub A V t (fun x y => columnMult S (β x) y) act] with x a w e
  have left : tagMaskedColumn φ K (A - t • V) x = φ x • K ((A - t • V : Column 3 Y) x) := a
  have right : tagMaskedColumn φ K' V x = φ x • K' (V x) := w
  rw [left,right,map_smul]
  by_cases hx : x ∈ ball (0 : Phys) R
  · have step : (A - t • V : Column 3 Y) x = -columnMult S (β x) (V x) := e hx
    have op : oneHoleSignedTagOp L β x (K' (V x)) = -K (columnMult S (β x) (V x)) := by
      change -L (gateCLM S n (β x) (K' (V x))) = _
      rw [gateCLM_apply,restore x]
    rw [step,map_neg,op]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (inside h)),zero_smul,zero_smul]

end

-- The auxiliary Hessian needs a finite bound only in this cell.
private theorem double_tag_hessian {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (D : F → Prop) (w : energyGraph 3 I) (G : Column 3 H) (U : Set (Space 3))
    (base : ∀ θ : energyGraph 3 I, InteriorEnergyTest I U θ →
      (∀ᵐ x ∂volume, D (energyTransverse I θ x)) → EnergyEquationAt I w θ G 0)
    (B : F →L[ℝ] F) (K J : H →L[ℝ] H) (compat : I.comp B = K.comp I)
    (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ u : F, ‖B u‖^2 ≤ inner ℝ u (B (B u)) + ‖J (I u)‖^2)
    (range : ∀ u, D (B (B u))) (φ : Cutoff 3) (inside : tsupport (⇑φ) ⊆ U) :
    ∃ T : ℝ, OneHoleHessian (tagMaskedColumn φ K (energyValue I w)) T := by
  let loss := fun i : Fin 3 => ‖J.compLpL 2 volume (energyGradient I i (cutEnergy I φ w))‖
  obtain ⟨Y,hY⟩ := (Set.finite_range loss).bddAbove
  exact ⟨_,oneHole_cut_hessian I D w G U base B K J compat sym ims range φ inside
    le_rfl le_rfl (Y := Y) (fun i => hY ⟨i,rfl⟩)⟩

-- Transport only the source slot. The gate and the two value columns
-- are fixed before the equality is used.
private theorem double_tag_energy_source {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (C : ℝ) (u y : Column 3 H) {f g : Column 3 H}
    (eq : f = g) (pay : OneHoleDoubleEnergy I C u f y) : OneHoleDoubleEnergy I C u g y :=
  (congrArg (fun z => OneHoleDoubleEnergy I C u z y) eq).mp pay

theorem oneHole_double_tag {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ_c ∧ r ≤ r_obs / 4 ∧ ∀ p q m : ℕ,
    ∃ (C C' : ℝ) (L₀ : ℕ), 0 ≤ C ∧ 0 ≤ C' ∧
    ∀ R : ℝ, 0 < R → R ≤ r → ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let n := spectators M l
        let z := cellPoint S c
        let s := δ / 2 / (l : ℝ)
        let b := oneHoleSmoothMask S n z (δ / 4 / (l : ℝ))
        let I := Q.evaluation.restrictScalars ℝ
        let t := shift + oneHoleNuclearPart M l hl g z 0
        let gate := fun (a i j : ℕ) =>
          (oneHoleLiftGateMap S z s (E.oneHoleWeightRep η hη c r_obs a i) j).restrictScalars ℝ
        let K := gate p q (m+6)
        let J := gate p (q+1) (m+5)
        let K' := gate (p+1) q (m+5)
        let J' := gate (p+1) (q+1) (m+4)
        let L := (gateCLM S n (oneHoleSmoothRep z s n *
          E.oneHoleWeightRep η hη c r_obs (-1) 0)).restrictScalars ℝ
        let β := E.oneHoleIncrementRep η hη c
        ∃ (v : energyGraph 3 I) (A : Column 3 (ColumnSpace S n)),
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            energyValue I v x = cuspGauge Z x • b (E.chartColumn c x)) ∧
          (∀ᵐ x ∂volume, x ∈ ball 0 R →
            A x = (t : ℂ) • energyValue I v x - columnMult S (β x) (energyValue I v x)) ∧
          ∀ φ : Cutoff 3, tsupport (⇑φ) ⊆ ball 0 R →
            let V := energyValue I v
            let P := tagMaskedColumn φ K (A - t • V)
            let G := originalDriftForcing I Z (⇑A) v
            let reg := originalDriftForcing I Z (⇑(t • V)) v
            let U := K.compLpL 2 volume (cutColumn φ reg - chartError I φ v)
            let W := tagMaskedColumn φ K' V
            (∀ᵐ x ∂volume, P x = oneHoleSignedTagOp L β x (W x)) ∧
            OneHoleDoubleProduct (oneHoleSignedTagOp L β) W P ∧
            OneHoleDoubleEnergy I C (tagMaskedColumn φ K V) (P+U) (tagMaskedColumn φ J V) ∧
            (∃ T : ℝ, OneHoleHessian W T) ∧
            OneHoleDoubleEnergy I C' W
              (K'.compLpL 2 volume (cutColumn φ G - chartError I φ v)) (tagMaskedColumn φ J' V) := by
  refine Exists.elim (oneHole_tag_gauged_row M c hc hδ η hη hr hfit hclear)
    (fun r byR => ?_)
  refine Exists.elim byR (fun L₁ row => ?_)
  refine ⟨r,row.1,row.2.1,row.2.2.1,?_⟩
  intro p q m
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs p q (m+5))
    (fun C byC => ?_)
  refine Exists.elim byC (fun L₂ main => ?_)
  refine Exists.elim (oneHole_lift_power_gate M c hδ η hη r_obs (p+1) q (m+4))
    (fun C' byAux => ?_)
  refine Exists.elim byAux (fun L₃ aux => ?_)
  refine ⟨C,C',max L₁ (max L₂ L₃),main.1,aux.1,?_⟩
  intro R hR le l hl hL E g shift Q S n z s b I t gate K J K' J' L β
  have lim := max_le_iff.mp hL
  have gates := max_le_iff.mp lim.2
  refine Exists.elim (row.2.2.2 R hR le l hl lim.1 E g shift Q) (fun v byV => ?_)
  refine Exists.elim byV (fun A data => ?_)
  refine Exists.elim (main.2 l hl gates.1 E g shift Q) (fun B first => ?_)
  refine Exists.elim (aux.2 l hl gates.2 E g shift Q) (fun B' second => ?_)
  let D := fun f : Q.Carrier => OneHoleLiftTest z s (δ / 4 / (l : ℝ)) (Q.evaluation f)
  refine ⟨v,A,data.1,data.2.1,?_⟩
  intro φ inside V P G reg U W
  have val : ∀ᵐ x ∂volume, P x = oneHoleSignedTagOp L β x (W x) :=
    double_tag_source K K' L β A V t φ inside data.2.1
      (fun x => reciprocal_action E η hη c r_obs z s p q (m+2) (β x) (V x))
  refine ⟨val,oneHole_double_product_ae _ _ _ val,?_,?_,?_⟩
  · have pay := oneHole_double_energy I Q.evaluation_injective' D v G (ball 0 R) data.2.2
      B K J main.1 first.1 first.2.1 first.2.2.2 first.2.2.1 φ inside
    have split : K.compLpL 2 volume (cutColumn φ G - chartError I φ v) = P + U :=
      LiftRegularity.tag_split I K Z t v A φ
    exact double_tag_energy_source I C (tagMaskedColumn φ K V) (tagMaskedColumn φ J V)
      split pay
  · exact double_tag_hessian I D v G (ball 0 R) data.2.2 B' K' (Real.sqrt C' • J')
      second.1 second.2.1 second.2.2.2 second.2.2.1 φ inside
  · exact oneHole_double_energy I Q.evaluation_injective' D v G (ball 0 R) data.2.2
      B' K' J' aux.1 second.1 second.2.1 second.2.2.2 second.2.2.1 φ inside

private theorem double_tag_flat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : H →L[ℝ] H) (k : ℝ) (u f v w : H) (X : H → H)
    (gate : u = k • K f) (flat : k = 1) (diff : f = -X v) (read : v = w) :
    u = -K (X w) := by
  calc
    u = k • K f := gate
    _ = (1 : ℝ) • K f := congrArg (fun a : ℝ => a • K f) flat
    _ = K f := one_smul ℝ _
    _ = K (-X v) := congrArg K diff
    _ = -K (X v) := map_neg K _
    _ = -K (X w) := congrArg (fun y => -K (X y)) read

/-- Read the signed source of the two-step test in the actual projected
mode. The physical cutoff is one on the smaller concentric ball. -/
theorem oneHole_double_tag_projection {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {c : Phys} {δ Z R shift : ℝ} {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile}
    {Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
      (δ / 4 / (l : ℝ)) shift} {d : ℕ} {a : Fin (2*d+1)} {χ : Cutoff (2*d+3)}
    {w : energyGraph (2*d+3) (Q.evaluation.restrictScalars ℝ)}
    {F : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))}
    (mode : OneHoleLiftMode E g c δ Z R shift η hη Q d a χ w F) (hR : 0 < R)
    (K : ColumnSpace (Λ.supercell l hl) (spectators M l) →L[ℝ]
      ColumnSpace (Λ.supercell l hl) (spectators M l))
    (v : energyGraph 3 (Q.evaluation.restrictScalars ℝ))
    (A : Column 3 (ColumnSpace (Λ.supercell l hl) (spectators M l)))
    (ψ : Cutoff 3) (flat : ∀ x ∈ ball (0:Phys) R, ψ x = 1) :
    let S := Λ.supercell l hl
    let z := cellPoint S c
    let b := oneHoleSmoothMask S (spectators M l) z (δ / 4 / (l : ℝ))
    let t := shift + oneHoleNuclearPart M l hl g z 0
    let I := Q.evaluation.restrictScalars ℝ
    let V := energyValue I v
    let P := tagMaskedColumn ψ K (A - t • V)
    (∀ᵐ x ∂volume, x ∈ ball 0 R → V x = cuspGauge Z x • b (E.chartColumn c x)) →
    (∀ᵐ x ∂volume, x ∈ ball 0 R →
      A x = (t : ℂ) • V x - columnMult S (E.oneHoleIncrementRep η hη c x) (V x)) →
    ∀ φ : Cutoff (2*d+3), tsupport (⇑φ) ⊆ ball 0 R →
      tagMaskedColumn φ K (F - t • energyValue I w) =
        cutColumn φ (cuspSourceColumn (oneHoleCuspRate Z d - Z) χ
          (jetColumn (normalizedRealMode d a P))) := by
  intro S z b t I V P read act
  intro φ sub
  refine oneHole_gauged_increment_projection mode hR K P ?_ φ sub
  let X := fun (x : Phys) (y : ColumnSpace S (spectators M l)) =>
    columnMult S (E.oneHoleIncrementRep η hη c x) y
  filter_upwards [tagMaskedColumn_ae ψ K (A - t • V),double_tag_sub A V t X act,read]
    with x u diff rv hx
  have val : P x = ψ x • K ((A - t • V : Column 3 (ColumnSpace S (spectators M l))) x) := u
  have step : (A - t • V : Column 3 (ColumnSpace S (spectators M l))) x = -X x (V x) :=
    diff hx
  exact double_tag_flat K (ψ x) (P x) ((A - t • V : Column 3 (ColumnSpace S (spectators M l))) x)
    (V x) (cuspGauge Z x • b (E.chartColumn c x)) (X x) val (flat x hx) step (rv hx)

end ThermalCrystals.Ground
