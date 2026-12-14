import Divergence.ProjectionChildren

/-! The complete reconstruction loss on the product of spheres.
For each fitting row the predictor is the normalized root path
vector times its coefficient from the child and root values. -/
open Matrix Set Filter Topology
noncomputable section
namespace Divergence.ProjectionSquared
open Divergence.ProjectionDraw Divergence.ProjectionSphere Divergence.ProjectionErrors
open Divergence.ProjectionChildren

variable {W C N V I J M : Type} [Fintype V] [Fintype N] [Fintype I]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace C] [Fintype J]

def slice (s : Face W J C) (t : ℝ) : Face W (Option J) C :=
  let k := Real.sqrt (1 - t*t)
  let y := ProjectionRoot.insert s.1.val.2 k t
  if ht : 0 ≤ 1-t*t then
    (⟨(k • s.1.val.1,y),by
      have h := s.1.property
      simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,y,Fintype.sum_option,
        ProjectionRoot.insert,← Finset.mul_sum,show k^2 = 1-t*t from Real.sq_sqrt ht]
      linarith only [congrArg (fun a : ℝ => (1-t*t)*a) h]⟩,s.2)
  else (⟨(0,ProjectionRoot.insert s.1.val.2 0 1),by
    simp [Fintype.sum_option,ProjectionRoot.insert]⟩,s.2)

variable (T : Matrix N V ℝ) (R : Tree V N I W C) (a : ℝ) (A : Frame V I J)

def output (p : Face W (Option J) C) (n : N) (i : Columns I J) :=
  let x := ProjectionRows.row T a A n
  let w := Sum.elim (R.U p.2 p.1.val.1) p.1.val.2
  let e := R.L (basePoint T a A,p.2) p.1.val.1 n
  (e + ∑ j, p.1.val.2 j * x (.inr j)) * w i

def loss (p : Face W (Option J) C) :=
  ∑ n, a * ∑ i, (ProjectionRows.row T a A n i - output T R a A p n i)^2

variable [DecidableEq I] [LinearOrder J]

theorem output_eq (j : J) (s : Face W J C) {t : ℝ} (ht : 0 ≤ 1-t*t)
    (n : N) (i : Columns I J) :
    output T R a A (slice s t) n i =
      predict (ProjectionRows.row T a A n) ((ProjectionChildren.family T R a j).v s) t
        (activated T R a A s n) i := by
  unfold output slice
  dsimp only
  rw [dif_pos ht]
  cases i <;>
    simp [predict,direct,w,activated,ProjectionChildren.family,ProjectionSphere.family,map_smul]

theorem expansion (ha : 0 < a) (j : J) (s : Face W J C) {t : ℝ} (ht : 0 ≤ 1-t*t) :
    loss T R a A (slice s t) = baseline T a A -
      ProjectionRoot.full (covariance T a) A (ProjectionChildren.family T R a j) s t := by
  unfold loss
  simp_rw [output_eq T R a A j s ht]
  exact ProjectionErrors.identity T a A _ s _ (child_gain T R ha j A s) ht

def face (π : Face W (Option J) C → M) (s : Face W J C) := π (slice s 0)

/-- The observation identity is proved above. Here π is the quotient
map and F is the squared-error objective on the quotient. -/
def model (ha : 0 < a) (j : J) (π : Face W (Option J) C → M) (F : M → ℝ)
    (hF : ∀ p, F (π p) = loss T R a A p) :
    ProjectionRoot.Model (covariance T a) A (ProjectionChildren.family T R a j) F (face π) where
  slice s t := π (slice s t)
  base _ := rfl
  c := baseline T a A
  ρ := 1
  positive := one_pos
  objective s := by
    have hn : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ 1-t*t :=
      (ProjectionSlice.radial.continuousAt.eventually (lt_mem_nhds
        (by norm_num : (0:ℝ) < 1-0*0))).mono (fun _ h => h.le)
    filter_upwards [hn] with t ht
    rw [hF,one_mul,expansion T R a A ha j s ht]

end Divergence.ProjectionSquared
