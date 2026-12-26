import Juggler.Descent

namespace Juggler.Block313

private theorem checked1 : oddBlock 11 2564097 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2566145 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2568193 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2570241 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2564097 ≤ i) (hi : i < 2572289) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2568193
  ·
    by_cases cut1_2 : i < 2566145
    ·
      exact oddBlockSound 11 2564097 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2566145 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2570241
    ·
      exact oddBlockSound 11 2568193 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2570241 checked4 i (by omega) (by omega)

end Juggler.Block313
