import Juggler.Descent

namespace Juggler.Block273

private theorem checked1 : oddBlock 11 2236417 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2238465 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2240513 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2242561 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2236417 ≤ i) (hi : i < 2244609) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2240513
  ·
    by_cases cut1_2 : i < 2238465
    ·
      exact oddBlockSound 11 2236417 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2238465 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2242561
    ·
      exact oddBlockSound 11 2240513 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2242561 checked4 i (by omega) (by omega)

end Juggler.Block273
