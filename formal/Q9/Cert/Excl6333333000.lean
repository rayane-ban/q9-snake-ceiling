module

public import Q9.Cert.Excl6333333000.P0
public import Q9.Cert.Excl6333333000.P1
public import Q9.Cert.Excl6333333000.P2
public import Q9.Cert.Excl6333333000.P3
public import Q9.Cert.Excl6333333000.P4
public import Q9.Cert.Excl6333333000.P5

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Q9.Cert.Excl6333333000
open Q9.Enc Q9.Rup

theorem hend : ch35.en = lem.length := by decide +kernel

theorem sound (inS : Nat → Bool) (h : Hyp spec inS) : False :=
  refuteC spec inS h tags lem [ch0, ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8, ch9, ch10, ch11, ch12, ch13, ch14, ch15, ch16, ch17, ch18, ch19, ch20, ch21, ch22, ch23, ch24, ch25, ch26, ch27, ch28, ch29, ch30, ch31, ch32, ch33, ch34, ch35] specok
    (chain_cons rfl c0 (chain_cons rfl c1 (chain_cons rfl c2 (chain_cons rfl c3 (chain_cons rfl c4 (chain_cons rfl c5 (chain_cons rfl c6 (chain_cons rfl c7 (chain_cons rfl c8 (chain_cons rfl c9 (chain_cons rfl c10 (chain_cons rfl c11 (chain_cons rfl c12 (chain_cons rfl c13 (chain_cons rfl c14 (chain_cons rfl c15 (chain_cons rfl c16 (chain_cons rfl c17 (chain_cons rfl c18 (chain_cons rfl c19 (chain_cons rfl c20 (chain_cons rfl c21 (chain_cons rfl c22 (chain_cons rfl c23 (chain_cons rfl c24 (chain_cons rfl c25 (chain_cons rfl c26 (chain_cons rfl c27 (chain_cons rfl c28 (chain_cons rfl c29 (chain_cons rfl c30 (chain_cons rfl c31 (chain_cons rfl c32 (chain_cons rfl c33 (chain_cons rfl c34 (chain_cons rfl c35 (chain_nil hend))))))))))))))))))))))))))))))))))))) hlast hpos

end Q9.Cert.Excl6333333000
