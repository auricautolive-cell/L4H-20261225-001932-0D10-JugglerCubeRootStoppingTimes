import Juggler.Descent

namespace Juggler.Block287

private theorem checked1 : oddBlock 11 2351105 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2353153 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2355201 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2357249 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2351105 ≤ i) (hi : i < 2359297) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2355201
  ·
    by_cases cut1_2 : i < 2353153
    ·
      exact oddBlockSound 11 2351105 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2353153 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2357249
    ·
      exact oddBlockSound 11 2355201 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2357249 checked4 i (by omega) (by omega)

end Juggler.Block287
