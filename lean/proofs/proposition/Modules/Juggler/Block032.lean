import Juggler.Descent

namespace Juggler.Block032

private theorem checked1 : oddBlock 11 262145 = true := by decide +kernel
private theorem checked2 : oddBlock 11 264193 = true := by decide +kernel
private theorem checked3 : oddBlock 11 266241 = true := by decide +kernel
private theorem checked4 : oddBlock 11 268289 = true := by decide +kernel

theorem covered (i : Nat) (lo : 262145 ≤ i) (hi : i < 270337) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 266241
  ·
    by_cases cut1_2 : i < 264193
    ·
      exact oddBlockSound 11 262145 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 264193 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 268289
    ·
      exact oddBlockSound 11 266241 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 268289 checked4 i (by omega) (by omega)

end Juggler.Block032
