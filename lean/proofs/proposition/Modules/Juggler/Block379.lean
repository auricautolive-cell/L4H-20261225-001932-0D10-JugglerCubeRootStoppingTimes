import Juggler.Descent

namespace Juggler.Block379

private theorem checked1 : oddBlock 11 3104769 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3106817 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3108865 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3110913 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3104769 ≤ i) (hi : i < 3112961) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3108865
  ·
    by_cases cut1_2 : i < 3106817
    ·
      exact oddBlockSound 11 3104769 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3106817 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3110913
    ·
      exact oddBlockSound 11 3108865 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3110913 checked4 i (by omega) (by omega)

end Juggler.Block379
