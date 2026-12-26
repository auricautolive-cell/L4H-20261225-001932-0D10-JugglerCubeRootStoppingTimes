import Juggler.Descent

namespace Juggler.Block378

private theorem checked1 : oddBlock 11 3096577 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3098625 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3100673 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3102721 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3096577 ≤ i) (hi : i < 3104769) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3100673
  ·
    by_cases cut1_2 : i < 3098625
    ·
      exact oddBlockSound 11 3096577 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3098625 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3102721
    ·
      exact oddBlockSound 11 3100673 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3102721 checked4 i (by omega) (by omega)

end Juggler.Block378
