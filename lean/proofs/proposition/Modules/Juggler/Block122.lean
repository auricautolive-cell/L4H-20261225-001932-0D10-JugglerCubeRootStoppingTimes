import Juggler.Descent

namespace Juggler.Block122

private theorem checked1 : oddBlock 11 999425 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1001473 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1003521 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1005569 = true := by decide +kernel

theorem covered (i : Nat) (lo : 999425 ≤ i) (hi : i < 1007617) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1003521
  ·
    by_cases cut1_2 : i < 1001473
    ·
      exact oddBlockSound 11 999425 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1001473 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1005569
    ·
      exact oddBlockSound 11 1003521 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1005569 checked4 i (by omega) (by omega)

end Juggler.Block122
