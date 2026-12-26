import Juggler.Descent

namespace Juggler.Block386

private theorem checked1 : oddBlock 11 3162113 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3164161 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3166209 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3168257 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3162113 ≤ i) (hi : i < 3170305) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3166209
  ·
    by_cases cut1_2 : i < 3164161
    ·
      exact oddBlockSound 11 3162113 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3164161 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3168257
    ·
      exact oddBlockSound 11 3166209 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3168257 checked4 i (by omega) (by omega)

end Juggler.Block386
