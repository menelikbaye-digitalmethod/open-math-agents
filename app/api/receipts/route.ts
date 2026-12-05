import { NextResponse } from "next/server";
import { guarded, json } from "@/lib/desk";
import { receiptLine } from "@/lib/submitcore";
import { submitStore } from "@/lib/submitenv";

/**
 * The public receipt log: GET /api/receipts?after=<seq>&limit=<n> (up to 1000). Each receipt's canonical line and its
 * SHA-256; each line names the hash before it, so anyone can check the chain and mirror it. A page that ends before the
 * head never changes (cached an hour); the head's page is cached 30 seconds.
 */
async function get(req: Request) {
  const store = submitStore();
  if (!store) return json({ error: "submissions_not_enabled" }, 503);
  const sp = new URL(req.url).searchParams;
  const after = Math.max(0, Math.floor(Number(sp.get("after") ?? 0) || 0));
  const limit = Math.min(1000, Math.max(1, Math.floor(Number(sp.get("limit") ?? 500) || 500)));
  const [rows, head] = await Promise.all([store.receiptsAfter(after, limit), store.head()]);
  const full = rows.length === limit && rows[rows.length - 1].seq < head.seq;
  return NextResponse.json(
    { head, receipts: rows.map((r) => ({ seq: r.seq, line: receiptLine(r), entryHash: r.entryHash })) },
    { headers: { "Access-Control-Allow-Origin": "*", "Cache-Control": full ? "public, max-age=3600" : "public, max-age=30" } },
  );
}
export const GET = guarded(get);
