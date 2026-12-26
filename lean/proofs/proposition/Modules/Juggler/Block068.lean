import Juggler.Descent

namespace Juggler.Block068

private theorem checked1 : oddBlock 11 557057 = true := by decide +kernel
private theorem checked2 : oddBlock 11 559105 = true := by decide +kernel
private theorem checked3 : oddBlock 11 561153 = true := by decide +kernel
private theorem checked4 : oddBlock 11 563201 = true := by decide +kernel

theorem covered (i : Nat) (lo : 557057 ≤ i) (hi : i < 565249) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 561153
  ·
    by_cases cut1_2 : i < 559105
    ·
      exact oddBlockSound 11 557057 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 559105 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 563201
    ·
      exact oddBlockSound 11 561153 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 563201 checked4 i (by omega) (by omega)

end Juggler.Block068
