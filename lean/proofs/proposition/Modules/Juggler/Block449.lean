import Juggler.Descent

namespace Juggler.Block449

private theorem checked1 : oddBlock 11 3678209 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3680257 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3682305 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3684353 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3678209 ≤ i) (hi : i < 3686401) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3682305
  ·
    by_cases cut1_2 : i < 3680257
    ·
      exact oddBlockSound 11 3678209 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3680257 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3684353
    ·
      exact oddBlockSound 11 3682305 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3684353 checked4 i (by omega) (by omega)

end Juggler.Block449
