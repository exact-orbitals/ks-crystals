import ThermalCrystals.Ground.OneHoleJetLiftDoubleEnergy
import ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
import ThermalCrystals.Ground.OneHoleJetLiftCoordinateCut

/-! # Move a vanishing cutoff past both physical differences

Take the weak derivative of the first quotient. This leaves two
ordinary first-step cutoff commutators. The constants have no inverse
step even when the segment crosses the edge of the physical chart.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private cut_comm from ThermalCrystals.Ground.OneHoleJetLiftPairCut
open private diff_add from ThermalCrystals.Ground.OneHoleJetLiftPairBound
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource
attribute [local instance] InnerProductSpace.complexToReal

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem reverse_comm (φ : Cutoff 3) (u : Column 3 H) {D B T : ℝ}
    (c : Fin 3) (t : ℝ) (cap : ∀ x, |cutDeriv c φ x| ≤ D) (mass : ‖u‖ ≤ B)
    (pay : ‖difference (EuclideanSpace.single c 1) t (cutColumn φ u)‖ ≤ T) :
    ‖cutColumn φ (difference (EuclideanSpace.single c 1) t u)‖ ≤ T + D*B := by
  let d := EuclideanSpace.single c (1:ℝ)
  have eq := (norm_sub_le (difference d t (cutColumn φ u))
    (difference d t (cutColumn φ u) - cutColumn φ (difference d t u))).trans
    (add_le_add pay (cut_comm φ c cap u mass t))
  rwa [sub_sub_cancel] at eq

theorem oneHole_double_cut (φ : Cutoff 3) (u : Column 3 H) {D B T : ℝ}
    (cap : OneHoleCutBudget φ D) (mass : ‖u‖ ≤ B) (first : OneHoleGradient u B)
    (c : Fin 3) (t : ℝ) (paid : ∀ k h, ‖oneHoleDouble c k t h (cutColumn φ u)‖ ≤ T)
    (k : Fin 3) (h : ℝ) :
    ‖cutColumn φ (oneHoleDouble c k t h u)‖ ≤ T + 5*D*B := by
  let d := EuclideanSpace.single c (1:ℝ)
  obtain ⟨g,w,b⟩ := first
  have cost := (difference_norm_le _ _ w c t).trans (b c)
  have weak := oneHole_difference_weak u g w d t
  have row := cutColumn_gradient φ u g w
  have drow := oneHole_difference_weak _ _ row d t
  obtain ⟨v,dv,bv⟩ := oneHole_gradient_of_steps (difference d t (cutColumn φ u)) paid
  have same : difference d t (cutColumn (cutDeriv k φ) u + cutColumn φ (g k)) = v k :=
    tendsto_nhds_unique (difference_tendsto _ _ drow k) (difference_tendsto _ _ dv k)
  have lower : ‖difference d t (cutColumn (cutDeriv k φ) u)‖ ≤ D*B + D*B := by
    obtain ⟨l,dl,bl⟩ := oneHole_gradient_cut (cutDeriv k φ) (cap.2.1 k) (cap.2.2 k)
      u g w mass b
    exact (difference_norm_le _ _ dl c t).trans (bl c)
  rw [diff_add] at same
  have upper : ‖difference d t (cutColumn φ (g k))‖ ≤ T + (D*B+D*B) := by
    rw [eq_sub_of_add_eq' same]
    exact (norm_sub_le _ _).trans (add_le_add (bv k) lower)
  have main := reverse_comm φ (g k) c t (cap.2.1 c) (b k) upper
  have der := (difference_norm_le _ _ (cutColumn_gradient φ _ _ weak) k h).trans
    ((norm_add_le _ _).trans (add_le_add (oneHole_cut_le _ _ (cap.2.1 k) cost) main))
  exact (reverse_comm φ (difference d t u) k h (cap.2.1 k) cost der).trans_eq (by ring)

/-- Apply the original equation with a vanishing multiplier φ. The
undifferentiated chart W needs three ordinary derivatives and the
IMS loss needs only the Hessian of its first row at index a. -/
theorem oneHole_double_coord (I : F →L[ℝ] H) {C T B D Y : ℝ} (hC : 0 ≤ C)
    (φ : Cutoff 3) (cap : OneHoleCutBudget φ D)
    (first : ∀ i, OneHoleCutBudget (cutDeriv i φ) D)
    (second : ∀ i j, OneHoleCutBudget (cutDeriv j (cutDeriv i φ)) D)
    (W U V : Column 3 H) (law : OneHoleDoubleEnergy I C (cutColumn φ W) U V)
    (g l : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN W (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    (loss : HasHilbertWeakGradientN V (fun j => l j))
    (mass : ‖W‖ ≤ B) (bg : ∀ i, ‖g i‖ ≤ B) (bp : ∀ i j, ‖p i j‖ ≤ B)
    (third : ∀ i j, OneHoleGradient (p i j) B)
    (a b : Fin 3) (src : OneHoleHessian U T) (err : OneHoleHessian (l a) Y)
    (c k : Fin 3) (t h : ℝ) :
    ‖cutColumn φ (oneHoleDouble c k t h (p a b))‖ ≤
      Real.sqrt (4 * (T^2 + C * Y^2)) + 17*D*B := by
  let d := fun i => cutColumn (cutDeriv i φ) W + cutColumn φ (g i)
  let lo := fun i j => (cutColumn (cutDeriv j (cutDeriv i φ)) W +
    cutColumn (cutDeriv i φ) (g j)) + cutColumn (cutDeriv j φ) (g i)
  let z := fun i j => lo i j + cutColumn φ (p i j)
  have wd : HasHilbertWeakGradientN (cutColumn φ W) (fun i => d i) :=
    cutColumn_gradient φ W g weak
  have dz (i : Fin 3) : HasHilbertWeakGradientN (d i) (fun j => z i j) := by
    simpa only [d,z,lo,add_assoc] using gradient_add
      (cutColumn_gradient (cutDeriv i φ) W g weak) (cutColumn_gradient φ (g i) (p i) (grad i))
  have hg (j i : Fin 3) : OneHoleHessian (cutColumn (cutDeriv j φ) (g i)) (4*D*B) := by
    have all := third i
    unfold OneHoleGradient at all
    choose r h₁ h₂ using all
    exact oneHole_hessian_cut _ (first j) (g i) (p i) r (grad i) h₁ (bg i) (bp i) h₂
  have lower := oneHole_hessian_add (oneHole_hessian_add
    (oneHole_hessian_cut _ (second a b) W g p weak grad mass bg bp) (hg a b)) (hg b a)
  let Q := Real.sqrt (4 * (T^2 + C * Y^2))
  have step (j : Fin 3) (s : ℝ) :
      ‖oneHoleDouble c j t s (cutColumn φ (p a b))‖ ≤ Q + (4*D*B + 4*D*B + 4*D*B) := by
    have hz := oneHole_double_hessian_le I hC law d l z wd dz loss a b c j t s src err
    have hl : ‖oneHoleDouble c j t s (lo a b)‖ ≤ 4*D*B + 4*D*B + 4*D*B :=
      oneHole_double_le lower c j t s
    have sum : oneHoleDouble c j t s (z a b) = oneHoleDouble c j t s (lo a b) +
        oneHoleDouble c j t s (cutColumn φ (p a b)) := by
      simp only [oneHoleDouble,z,diff_add]
    rw [eq_sub_of_add_eq' sum.symm]
    exact (norm_sub_le _ _).trans (add_le_add hz hl)
  exact (oneHole_double_cut φ (p a b) cap (bp a b) (third a b) c t step k h).trans_eq
    (by unfold Q; ring)

end ThermalCrystals.Ground.LiftRegularity
