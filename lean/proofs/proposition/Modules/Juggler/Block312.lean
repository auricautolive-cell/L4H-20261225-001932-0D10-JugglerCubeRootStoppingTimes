import Juggler.Descent

namespace Juggler.Block312

private theorem checked1 : oddBlock 11 2555905 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2557953 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2560001 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2562049 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2555905 ≤ i) (hi : i < 2564097) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2560001
  ·
    by_cases cut1_2 : i < 2557953
    ·
      exact oddBlockSound 11 2555905 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2557953 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2562049
    ·
      exact oddBlockSound 11 2560001 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2562049 checked4 i (by omega) (by omega)

end Juggler.Block312
