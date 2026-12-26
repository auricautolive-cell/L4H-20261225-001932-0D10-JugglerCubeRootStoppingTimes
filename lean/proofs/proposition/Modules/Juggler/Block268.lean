import Juggler.Descent

namespace Juggler.Block268

private theorem checked1 : oddBlock 11 2195457 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2197505 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2199553 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2201601 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2195457 ≤ i) (hi : i < 2203649) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2199553
  ·
    by_cases cut1_2 : i < 2197505
    ·
      exact oddBlockSound 11 2195457 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2197505 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2201601
    ·
      exact oddBlockSound 11 2199553 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2201601 checked4 i (by omega) (by omega)

end Juggler.Block268
