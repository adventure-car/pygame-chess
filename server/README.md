# Pygame Chess server

With this server running, `chess.py` and `chess.html` players can find each other on **any network**, with no firewall
rules, router changes or PeerJS. Every player connects *out* to the server, and the server passes game messages
between them.

It provides:
- **Codes:** each player gets a code like `k3m-9q2`. Anyone online can challenge, watch or invite them with it.
- **Find a match:** pairs players who want the same mode, rated with rated (similar ratings) or unrated with unrated.
- **Players online:** a list on the Play online screen, with a Challenge button for each player.
- **The daily puzzle:** you make the puzzles on a password-protected admin page.

The server uses only the Python standard library, so there's nothing to install.

## Setting it up on AWS Lightsail

1. **Create the instance.** In the [Lightsail console](https://lightsail.aws.amazon.com/), create an instance:
   - Platform: **Linux/Unix**. Blueprint: **OS Only → Ubuntu 24.04 LTS**.
   - The smallest plan is plenty.
2. **Give it a fixed address.** Open the instance's **Networking** tab and attach a **static IP**. Otherwise the
   address changes when the instance restarts.
3. **Check the firewall.** On the same tab, under *IPv4 Firewall*, make sure **HTTP (TCP 80)** is allowed. It is by
   default.
4. **Install the server.** Click **Connect using SSH** and run:
   ```bash
   curl -fsSL https://raw.githubusercontent.com/adventure-car/pygame-chess/main/server/setup.sh | sudo bash
   ```
   It installs the server as a service that starts on boot and restarts if it crashes. At the end it prints the
   server's address, the admin page link and your **admin password**. Keep the password to yourself.
5. **Point the game at it.** In both `chess.py` and `chess.html`, set the default server near the top of the
   online code to your static IP:
   ```python
   DEFAULT_SERVER = "203.0.113.5"      # chess.py
   ```
   ```js
   const DEFAULT_SERVER = "203.0.113.5";   // chess.html
   ```
   Commit that, and everyone gets it through the launcher and the browser auto-update. Until then, players can type
   the address in **Settings → Online server**.

### Updating the server
Run the same command again. It pulls the latest version from GitHub and restarts the service:
```bash
curl -fsSL https://raw.githubusercontent.com/adventure-car/pygame-chess/main/server/setup.sh | sudo bash
```

### Useful commands
```bash
sudo systemctl status pygame-chess          # is it running?
sudo journalctl -u pygame-chess -f          # live log: who connects, matches made
sudo cat /var/lib/pygame-chess/admin_password.txt
```

## Daily puzzles (admin page)

Open `http://YOUR-IP/admin` and log in with the admin password.
1. **Set up the position:** pick a piece, then click squares. Right-click empties a square.
2. **Record the solution:** press *Start recording*, then play the solver's move, the opponent's reply, and so on.
   Finish on the solver's move. If that last move is checkmate, players can solve the puzzle with any mating move.
3. **Save:** choose a date and save. Each day shows that day's puzzle, or the latest earlier one if a day has none,
   so you can schedule puzzles ahead. Dates are UTC.

**Security:** after 10 wrong passwords in 10 minutes, the admin page locks for a while. The page uses plain
`http://`, though, so the password can be read by anyone on the same network as you, such as public Wi-Fi. If that
matters to you, either:
- log in only from a network you trust, or
- use an SSH tunnel: run `ssh -L 8080:localhost:80 ubuntu@YOUR-IP` (with your Lightsail SSH key) and open
  `http://localhost:8080/admin`. The password then travels inside the encrypted SSH connection.

To choose your own password instead of the generated one, add `Environment=CHESS_ADMIN_PASSWORD=...` to
`/etc/systemd/system/pygame-chess.service`, then run `sudo systemctl daemon-reload && sudo systemctl restart pygame-chess`.

## Notes
- **Opening `chess.html`:** browsers must open `chess.html` as a downloaded file. A page served over `https://` (from
  a website) can't connect to an `http://` server unless you put HTTPS in front of it, for example Caddy with a domain.
- **Running it yourself:** `python3 server/chess_server.py` runs it on port 8765. Settings come from environment
  variables: `PORT`, `HOST`, `CHESS_ADMIN_PASSWORD`, `CHESS_DATA_DIR`.
- **Ratings** are still kept by each player's own game, as before; the server only uses them for pairing.
