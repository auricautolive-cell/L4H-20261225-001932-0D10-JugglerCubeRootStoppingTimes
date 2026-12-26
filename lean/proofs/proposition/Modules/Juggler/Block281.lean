import Juggler.Descent

namespace Juggler.Block281

private theorem checked1 : oddBlock 11 2301953 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2304001 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2306049 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2308097 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2301953 ≤ i) (hi : i < 2310145) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2306049
  ·
    by_cases cut1_2 : i < 2304001
    ·
      exact oddBlockSound 11 2301953 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2304001 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2308097
    ·
      exact oddBlockSound 11 2306049 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2308097 checked4 i (by omega) (by omega)

end Juggler.Block281
