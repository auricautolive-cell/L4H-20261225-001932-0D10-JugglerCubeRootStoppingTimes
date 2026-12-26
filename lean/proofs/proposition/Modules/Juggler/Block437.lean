import Juggler.Descent

namespace Juggler.Block437

private theorem checked1 : oddBlock 11 3579905 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3581953 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3584001 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3586049 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3579905 ≤ i) (hi : i < 3588097) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3584001
  ·
    by_cases cut1_2 : i < 3581953
    ·
      exact oddBlockSound 11 3579905 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3581953 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3586049
    ·
      exact oddBlockSound 11 3584001 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3586049 checked4 i (by omega) (by omega)

end Juggler.Block437
