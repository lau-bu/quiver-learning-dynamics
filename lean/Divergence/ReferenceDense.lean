import Divergence.ReferenceTanh
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-! Fully connected scalar networks. Widths are encoded by n for a
layer of n+1 neurons, so no layer is empty. Every hidden layer has
a free weight matrix and a bias, followed by tanh. The last linear
layer has one scalar output. The parameters form one Euclidean space. -/

open Set Filter Topology Module
noncomputable section
namespace Divergence.ReferenceDense

abbrev Vector (n : ℕ) := Fin (n+1) → ℝ
abbrev Row (n : ℕ) := Option (Fin (n+1))

/-- The index type of all real weights, including each hidden bias. -/
def Index : ℕ → List ℕ → Type
  | n, [] => Fin (n+1)
  | n, m::layers => (Fin (m+1) × Row n) ⊕ Index m layers

@[instance_reducible] private def indices : (n : ℕ) → (layers : List ℕ) → Fintype (Index n layers)
  | n, [] => inferInstanceAs (Fintype (Fin (n+1)))
  | n, m::layers => by
      letI := indices m layers
      exact inferInstanceAs (Fintype ((Fin (m+1) × Row n) ⊕ Index m layers))

instance (n : ℕ) (layers : List ℕ) : Fintype (Index n layers) := indices n layers

abbrev Weights (n : ℕ) (layers : List ℕ) := EuclideanSpace ℝ (Index n layers)

def row {n : ℕ} (w : Row n → ℝ) (x : Vector n) :=
  w none + ∑ i, w (some i) * x i

def readout {n : ℕ} (w : Vector n) : Row n → ℝ
  | none => 0
  | some i => w i

def evaluate : (n : ℕ) → (layers : List ℕ) →
    (Index n layers → ℝ) → Vector n → ℝ
  | _, [], w, x => row (readout w) x
  | _, m::layers, w, x => evaluate m layers (fun j => w (Sum.inr j))
      (fun i => Real.tanh (row (fun j => w (Sum.inl (i,j))) x))

def network (n : ℕ) (layers : List ℕ) (w : Weights n layers) (x : Vector n) :=
  evaluate n layers w x

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem row_analytic {n : ℕ} {w : A → Row n → ℝ} {x : A → Vector n} {a : A}
    (hw : ∀ i, AnalyticAt ℝ (fun u => w u i) a)
    (hx : ∀ i, AnalyticAt ℝ (fun u => x u i) a) :
    AnalyticAt ℝ (fun u => row (w u) (x u)) a := by
  let f := fun (i : Fin (n+1)) u => w u (some i) * x u i
  have hs : AnalyticAt ℝ (∑ i, f i) a :=
    Finset.analyticAt_sum _ fun i _ => (hw (some i)).mul (hx i)
  have hh := (hw none).add hs
  have eq : ((fun u => w u none) + ∑ i, f i) = (fun u => row (w u) (x u)) := by
    funext u
    simp only [Pi.add_apply,Finset.sum_apply,row,f]
  rw [← eq]
  exact hh

private theorem net_analytic (n : ℕ) (layers : List ℕ) (w : A → Index n layers → ℝ)
    (x : A → Vector n) (a : A)
    (hw : ∀ i, AnalyticAt ℝ (fun u => w u i) a)
    (hx : ∀ i, AnalyticAt ℝ (fun u => x u i) a) :
    AnalyticAt ℝ (fun u => evaluate n layers (w u) (x u)) a := by
  induction layers generalizing n with
  | nil =>
    refine row_analytic (w := fun a => readout (n := n) (w a)) ?_ hx
    rintro (_|i)
    · exact analyticAt_const
    · exact hw i
  | cons m layers ih =>
    apply ih m (fun u j => w u (Sum.inr j))
      (fun u i => Real.tanh (row (fun j => w u (Sum.inl (i,j))) (x u)))
    · exact fun i => hw (Sum.inr i)
    · intro i
      have h := row_analytic (w := fun u j => w u (Sum.inl (i,j))) (x := x)
        (fun j => hw (Sum.inl (i,j))) hx
      exact (ReferenceTanh.analytic _).comp h

theorem analytic (n : ℕ) (layers : List ℕ) (w : Weights n layers) (x : Vector n) :
    AnalyticAt ℝ (Function.uncurry (network n layers)) (w,x) := by
  refine net_analytic n layers (fun a : Weights n layers × Vector n => a.1)
    (fun a => a.2) (w,x) ?_ ?_
  · intro i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt _).comp analyticAt_fst
  · intro i
    let l : Vector n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (l.analyticAt _).comp analyticAt_snd

private def select (n : ℕ) (s b : ℝ) : Row n → ℝ
  | none => b
  | some i => if i = 0 then s else 0

private theorem selected (n : ℕ) (s b : ℝ) (x : Vector n) :
    row (select n s b) x = b + s*x 0 := by
  simp [row,select,ite_mul]

private theorem single (n : ℕ) (layers : List ℕ) :
    ∃ w : Index n layers → ℝ, ∀ x, evaluate n layers w x = Real.tanh^[layers.length] (x 0) := by
  induction layers generalizing n with
  | nil =>
    let w : Vector n := fun i => if i = 0 then 1 else 0
    have he : readout w = select n 1 0 := by funext i; cases i <;> rfl
    refine ⟨w,?_⟩
    intro x
    change row (readout w) x = x 0
    rw [he,selected]
    simp
  | cons m layers ih =>
    obtain ⟨w,h⟩ := ih m
    refine ⟨Sum.elim (fun i : Fin (m+1) × Row n => select n 1 0 i.2) w,?_⟩
    intro x
    simp only [evaluate,Sum.elim_inr,Sum.elim_inl,h,selected,one_mul,zero_add,
      List.length_cons,Function.iterate_succ_apply]

/-- A path through the network with any prescribed slope and bias
on the first input coordinate. -/
theorem path (n m : ℕ) (layers : List ℕ) (a s b : ℝ) :
    ∃ w, ∀ x, network n (m::layers) w x =
      Real.tanh^[layers.length+1] (s*(x 0-a)+b) := by
  obtain ⟨w,h⟩ := single m layers
  let θ : Index n (m::layers) → ℝ :=
    Sum.elim (fun i : Fin (m+1) × Row n => select n s (b-s*a) i.2) w
  refine ⟨WithLp.toLp 2 θ,?_⟩
  intro x
  change evaluate n (m::layers) θ x = _
  simp only [evaluate,θ,Sum.elim_inr,Sum.elim_inl,h,selected,Function.iterate_succ_apply]
  rw [show b-s*a+s*x 0 = s*(x 0-a)+b by ring]

end Divergence.ReferenceDense
