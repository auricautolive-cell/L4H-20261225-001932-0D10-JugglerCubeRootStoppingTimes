import Juggler.Descent

namespace Juggler.Block311

private theorem checked1 : oddBlock 11 2547713 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2549761 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2551809 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2553857 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2547713 ≤ i) (hi : i < 2555905) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2551809
  ·
    by_cases cut1_2 : i < 2549761
    ·
      exact oddBlockSound 11 2547713 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2549761 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2553857
    ·
      exact oddBlockSound 11 2551809 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2553857 checked4 i (by omega) (by omega)

end Juggler.Block311
