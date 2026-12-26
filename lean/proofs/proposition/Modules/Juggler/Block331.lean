import Juggler.Descent

namespace Juggler.Block331

private theorem checked1 : oddBlock 11 2711553 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2713601 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2715649 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2717697 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2711553 ≤ i) (hi : i < 2719745) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2715649
  ·
    by_cases cut1_2 : i < 2713601
    ·
      exact oddBlockSound 11 2711553 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2713601 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2717697
    ·
      exact oddBlockSound 11 2715649 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2717697 checked4 i (by omega) (by omega)

end Juggler.Block331
